"""Explore necessary conditions through degree six on the deletion lattices."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, groupby, product
from math import factorial
from pathlib import Path
from runpy import run_path

from sympy import Matrix, QQ, Rational, expand, factor_list, groebner, symbols
from sympy.polys.rings import ring

notes = Path(__file__).resolve().parent
search = run_path(str(notes / 'capped-boundary-deletions.py'))
direct_series = run_path(str(notes / 'capped-boundary-deletion-series.py'))
slopes = (Matrix([[-2, 1, 1], [0, 1, 0], [0, 0, 1]]),
          Matrix([[1, 0, 0], [1, -2, 1], [0, 0, 1]]),
          Matrix([[1, 0, 0], [0, 1, 0], [1, 1, -2]]))
certificate, scale, reciprocal = symbols('inv scale reciprocal')
peripheral_linear = ((((0,), 1),), (((1,), 1),), (((0,), -1), ((1,), -1)))
peripheral_quadratic = (((0, 1), Rational(-1, 2)), ((1, 0), Rational(1, 2)))


@cache
def slope_word(word):
    matrix = Matrix.eye(3)
    for letter in word:
        matrix *= slopes[letter]
    return tuple(matrix)


@cache
def quadratic_slopes():
    return tuple(Matrix(3, 3, laurent_jet(search['push']['normalized_power'](i, 1), 2))
                 - slope**2/2 for i, slope in enumerate(slopes))


@cache
def one_quadratic_slope(word):
    result = Matrix.zeros(3)
    for changed in range(len(word)):
        matrix = Matrix.eye(3)
        for i, letter in enumerate(word):
            matrix *= (quadratic_slopes() if i == changed else slopes)[letter]
        result += matrix
    return tuple(result)


def mixed_coefficients(colors, exponents, degree):
    coefficients = defaultdict(lambda: 0)
    for indices in combinations_with_replacement(range(len(colors)), degree):
        word = tuple(colors[i] for i in indices)
        if len(set(word)) < 3:
            continue
        multiplicity = 1
        for j in set(indices):
            multiplicity *= factorial(indices.count(j))
        coefficient = Rational(1, multiplicity)
        for i in indices:
            coefficient *= exponents[i]
        coefficients[word] += coefficient
    return {word: result for word, value in coefficients.items() if (result := expand(value)) != 0}


def peripheral_coefficients(coefficients, one_quadratic=False):
    words = defaultdict(lambda: 0)
    for word, value in coefficients.items():
        positions = [i for i, letter in enumerate(word) if letter == 2] if one_quadratic else [None]
        for changed in positions:
            options = [peripheral_quadratic if i == changed else peripheral_linear[letter]
                       for i, letter in enumerate(word)]
            for choice in product(*options):
                target = ()
                coefficient = value
                for letters, factor in choice:
                    target += letters
                    coefficient *= factor
                words[target] += coefficient
    return words


def matrix_coefficients(coefficients, evaluate=slope_word):
    terms = [0] * 9
    for word, value in coefficients.items():
        terms = [a + b * value for a, b in zip(terms, evaluate(word))]
    return tuple(terms)


def fifth_coefficients(colors, exponents, first_exponent):
    fourth = mixed_coefficients(colors, exponents, 4)
    fifth = mixed_coefficients(colors, exponents, 5)
    linear = matrix_coefficients(fifth)
    quadratic = matrix_coefficients(fourth, one_quadratic_slope)
    matrix = tuple(first_exponent*a + b for a, b in zip(linear, quadratic))
    deletion = peripheral_coefficients({w: first_exponent*c for w, c in fifth.items()})
    for word, value in peripheral_coefficients(fourth, one_quadratic=True).items():
        deletion[word] += value
    return (*matrix, *deletion.values())


def normalized_linear(expr):
    return expand(expr).as_content_primitive()[1]


def reduce_constraints(equations, exponents, variables):
    while True:
        if any(e == 0 for e in exponents):
            return None
        required = {normalized_linear(e) for e in exponents}
        reduced = []
        for equation in dict.fromkeys(equations):
            e = expand(equation)
            if not e:
                continue
            if e.is_number:
                return None
            _, factors = factor_list(e)
            essential = tuple(f for f, _ in factors if f not in required and -f not in required)
            if not essential:
                return None
            product = 1
            for factor in essential:
                product *= factor
            reduced.append(expand(product))
        linear = next(((p, v) for p in reduced for v in variables
                       if p.diff(v) != 0 and p.diff(v).is_number), None)
        if linear is None:
            return reduced, exponents, variables
        polynomial, variable = linear
        replacement = -polynomial.subs(variable, 0)/polynomial.diff(variable)
        exponents = tuple(expand(e.subs(variable, replacement)) for e in exponents)
        equations = tuple(p.subs(variable, replacement) for p in reduced)
        variables = tuple(v for v in variables if v != variable)


def test(colors, basis):
    variables = symbols(f'e:{len(basis)}')
    exps = tuple(sum(c*v for c, v in zip(row, variables)) for row in zip(*basis))
    cubic = mixed_coefficients(colors, exps, 3)
    c = reduce_constraints(tuple(cubic.values()), exps, variables)
    if c is None:
        return 'cubic'
    equations, exps, variables = c
    fourth = mixed_coefficients(colors, exps, 4)
    c = reduce_constraints((*equations, *peripheral_coefficients(fourth).values(),
                            *matrix_coefficients(fourth)), exps, variables)
    if c is None:
        return 'quartic'
    equations, exps, variables = c
    first = exps[0]
    pivot = next(p for p in variables if first.diff(p) != 0)
    substitution = (1-first.subs(pivot, 0))/first.diff(pivot)
    variables = tuple(v for v in variables if v != pivot)
    equations = [expand(p.subs(pivot, substitution)) for p in equations]
    exps = [expand(p.subs(pivot, substitution)) for p in exps]
    denominator = 1
    for p in dict.fromkeys(exps):
        denominator *= p
    quartic_ideal = groebner([*equations, certificate * denominator - 1], certificate, *variables,
                            order='grevlex', domain=QQ)
    if list(quartic_ideal) == [1]:
        return 'saturated quartic'

    # Keep the original first exponent. Once divided by its fourth power,
    # the degree-five coefficient is scale times F_5 plus a contribution from F_4.
    quintic = fifth_coefficients(colors, exps, scale)
    residues = []
    for equation in quintic:
        equation = expand(equation)
        constant = quartic_ideal.reduce(equation.coeff(scale, 0))[1]
        linear = quartic_ideal.reduce(equation.coeff(scale, 1))[1]
        if constant or linear:
            residues.append(constant + scale*linear)
    quintic_ideal = groebner([*quartic_ideal, *residues, reciprocal*scale - 1],
                            reciprocal, certificate, scale, *variables, order='grevlex', domain=QQ)
    if list(quintic_ideal) == [1]:
        return 'saturated quintic'
    return direct_series['sixth_order'](colors, exps, scale, quintic_ideal)


def laurent_jet(matrix, degree):
    def falling(x):
        value = 1
        for n in range(degree):
            value *= x-n
        return value // factorial(degree)

    return tuple(sum(falling(d)*c for d, c in p.items()) for row in matrix for p in row)


def calibrate():
    artin = search['artin']
    commutator = artin['commutator']
    inverse = artin['inverse']
    first = commutator(commutator((1,), (2,)), (3,))
    second = commutator(first, (1, 2, 3))
    for spelling, degree in ((first, 3), (second, 4), (inverse(second), 4)):
        spelling = artin['reduce_word'](spelling)
        assert spelling and all(not artin['reduce_word'](l for l in spelling if abs(l) != i)
                                for i in (1, 2, 3))
        runs = tuple((abs(l)-1, (1 if l > 0 else -1) * len(tuple(letters)))
                     for l, letters in groupby(spelling))
        colors, exponents = tuple(zip(*runs))
        if degree == 4:
            assert not search['fourth_spelling'](spelling)
            assert not mixed_coefficients(colors, exponents, 3)
        coefficients = mixed_coefficients(colors, exponents, degree)
        direct = search['push']['exact_matrix'](colors, exponents)
        assert tuple(matrix_coefficients(coefficients)) == laurent_jet(direct, degree)
    for spelling in (second, inverse(second), commutator(second, (1, 1))):
        spelling = artin['reduce_word'](spelling)
        assert not search['fourth_spelling'](spelling)
        runs = tuple((abs(l)-1, (1 if l > 0 else -1) * len(tuple(letters)))
                     for l, letters in groupby(spelling))
        colors, exponents = tuple(zip(*runs))
        assert not mixed_coefficients(colors, exponents, 3)
        direct = search['push']['exact_matrix'](colors, exponents)
        for multiplier in (1, -2):
            normalized = tuple(Rational(n, multiplier) for n in exponents)
            fifth = fifth_coefficients(colors, normalized, multiplier)
            assert not any(fifth[9:])
            assert tuple(multiplier**4*m for m in fifth[:9]) == laurent_jet(direct, 5)
    coefficient_ring, _ = ring('fixture', QQ)
    as_coefficients = lambda values: [coefficient_ring(n) for n in values]
    unchanged = lambda value: value
    assert direct_series['matrix_series'](colors, as_coefficients(exponents), coefficient_ring,
                                          unchanged, 6) == tuple(laurent_jet(direct, 6))
    assert not direct_series['free_series'](colors, as_coefficients(exponents), coefficient_ring,
                                           unchanged, 6)
    assert direct_series['free_series']((0, 1, 2, 1), as_coefficients((1, 1, 1, -2)),
                                       coefficient_ring, unchanged, 6) == {(1,)*6: 7}
    print('Checked cubic, quartic, scaled quintic, and direct sixth-order coefficients.',
          flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('minimum', type=int)
    parser.add_argument('maximum', type=int)
    args = parser.parse_args()
    if not 9 <= args.minimum <= args.maximum:
        parser.error('Require 9 <= MINIMUM <= MAXIMUM.')
    calibrate()
    for size in range(args.minimum, args.maximum+1):
        counts = Counter()
        for pattern in search['push']['color_patterns'](size):
            if min(pattern.count(c) for c in range(3)) < 3:
                continue
            counts['patterns'] += 1
            for base, basis in search['deletion_lattices'](pattern):
                assert not any(base)
                result = test(pattern, basis)
                label = result[0] if isinstance(result, tuple) else result
                counts[label] += 1
                print(size, ''.join(map(str, pattern)), len(basis), result, flush=True)
        print('finished', size, dict(counts), flush=True)


if __name__ == '__main__':
    main()
