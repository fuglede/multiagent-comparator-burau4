"""Exact Taylor and Magnus coefficients on a saturated exponent lattice."""
from functools import cache
from itertools import product

from sympy import QQ, Symbol, groebner, series
from sympy.polys.rings import ring


def binomial_coefficients(ring_, argument, degree):
    coefficients = [ring_.one]
    for k in range(1, degree+1):
        coefficients.append(coefficients[-1] * (argument-(k-1)) / k)
    return coefficients


@cache
def projector_rows(degree):
    u = Symbol('u')
    t = 1+u
    denominator = 1+t+t*t
    expansions = (series(-t**3/denominator, u, 0, degree+1).removeO(),
                  1+0*u,
                  series(-t**-1/denominator, u, 0, degree+1).removeO())
    return tuple(tuple(QQ.convert(p.coeff(u, i)) for i in range(degree+1))
                 for p in expansions)


def matrix_series(colors, exponents, ring_, reduce_poly, degree):
    """Multiply the jets of T_i^n, using the one-row difference from I."""
    rows = projector_rows(degree)
    value = [[[ring_.zero for _ in range(3)] for _ in range(3)] for _ in range(degree+1)]
    for i in range(3):
        value[0][i][i] = ring_.one
    for color, exponent in zip(colors, exponents):
        binomials = [reduce_poly(c) for c in binomial_coefficients(ring_, -3*exponent, degree)]
        factor = [[ring_.zero for _ in range(3)] for _ in range(degree+1)]
        for k in range(1, degree+1):
            for j in range(3):
                projector = rows[0 if color < j else 1 if color == j else 2]
                factor[k][j] = reduce_poly(sum(
                    (binomials[h]*projector[k-h] for h in range(1,k+1)), ring_.zero))
        for k in range(degree, 0, -1):
            for i, j in product(range(3), repeat=2):
                addition = sum((value[k-r][i][color]*factor[r][j] for r in range(1,k+1)),
                               ring_.zero)
                value[k][i][j] = reduce_poly(value[k][i][j] + addition)
    return tuple(p for row in value[degree] for p in row)


def free_multiply(left, right, degree, reduce_poly=lambda value: value):
    terms = {}
    for first, a in left.items():
        for second, b in right.items():
            if len(first)+len(second) <= degree:
                word = first+second
                terms[word] = terms.get(word, 0) + a*b
    return {word: value for word, c in terms.items() if (value := reduce_poly(c))}


@cache
def free_powers(color, degree):
    if color < 2:
        return tuple({(color,)*k: 1} for k in range(degree+1))
    # The third meridian maps to (1+y)^-1 (1+x)^-1.
    augmentation = {(1,)*i+(0,)*j: (-1)**(i+j) for i in range(degree+1)
                    for j in range(degree+1-i) if i+j}
    powers = [{(): 1}]
    for _ in range(degree):
        powers.append(free_multiply(powers[-1], augmentation, degree))
    return tuple(powers)


def free_series(colors, exponents, ring_, reduce_poly, degree):
    """Multiply the truncated fourth-deletion Magnus series."""
    value = {(): ring_.one}
    for color, exponent in zip(colors, exponents):
        factor = {}
        for coefficient, expansion in zip(binomial_coefficients(ring_, exponent, degree),
                                          free_powers(color, degree)):
            coefficient = reduce_poly(coefficient)
            for word, integer in expansion.items():
                factor[word] = factor.get(word, 0) + coefficient*integer
        factor = {word: reduced for word, c in factor.items() if (reduced := reduce_poly(c))}
        value = free_multiply(value, factor, degree, reduce_poly)
    return {word: c for word, c in value.items() if len(word) == degree}


def sixth_order(colors, normalized_exponents, scale, known, basis_for=groebner):
    """Add the sixth-order constraints with the actual signed scale."""
    degree = 6
    ring_, *_ = ring(known.gens, QQ, order=known.order)
    reducers = tuple(ring_.from_expr(p) for p in known)

    def reduce_poly(p):
        return p.rem(reducers) if p else ring_.zero

    exponents = [reduce_poly(ring_.from_expr(scale*e)) for e in normalized_exponents]
    deletion = free_series(colors, exponents, ring_, reduce_poly, degree)
    ideal = basis_for([*known, *(p.as_expr() for p in deletion.values())], *known.gens,
                      order=known.order, domain=QQ)
    if list(ideal) == [1]:
        return 'sixth deletion'
    reducers = tuple(ring_.from_expr(p) for p in ideal)
    matrix = matrix_series(colors, exponents, ring_, reduce_poly, degree)
    combined = basis_for([*ideal, *(p.as_expr() for p in matrix if p)], *known.gens,
                         order=known.order, domain=QQ)
    return 'sixth Laurent' if list(combined) == [1] else ('retained', tuple(combined))
