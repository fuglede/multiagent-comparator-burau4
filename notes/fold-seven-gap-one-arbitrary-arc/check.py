"""Exact Laurent classification for an arbitrary arc with a six-simple-arc tail."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm


def primitive(row):
    divisor = gcd(*row)
    if not divisor:
        return row
    if next(a for a in row if a) < 0:
        divisor = -divisor
    return [value // divisor for value in row]


def subtract(row, pivot_row, pivot):
    a, b = row[pivot], pivot_row[pivot]
    if not a:
        return row
    return primitive([b*x-a*y for x, y in zip(row, pivot_row)])


def reduce_rows(rows):
    basis = {}
    for row in rows:
        for pivot in sorted(basis):
            row = subtract(row, basis[pivot], pivot)
        if not any(row):
            continue
        pivot = next(i for i, value in enumerate(row) if value)
        basis[pivot] = primitive(row)
    for pivot in sorted(basis, reverse = True):
        for earlier in sorted(basis):
            if earlier >= pivot:
                break
            basis[earlier] = subtract(basis[earlier], basis[pivot], pivot)
    return basis


AFFINE_WZERO_EXPONENTTH = 6
ZERO_EXPONENT = (0,)*AFFINE_WZERO_EXPONENTTH
UNIT_EXPONENT = (0, 0, 0, 0, 0, 1)


def affine_add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def affine_scale(x, n):
    return tuple(a*n for a in x)


def affine_multiply(p, q):
    result = Counter()
    for x, a in p.items():
        for y, b in q.items():
            result[affine_add(x, y)]+=a*b
    return dict(result)


def phase(index):
    return tuple(int(j==index-2) for j in range(AFFINE_WZERO_EXPONENTTH)) if index!=1 else ZERO_EXPONENT


def reciprocity_equation():
    # The four groups are the paths in V11 divided by p(1-p²).
    p = {UNIT_EXPONENT:-1, ZERO_EXPONENT:-1, affine_scale(UNIT_EXPONENT, -1):-1}
    p2 = affine_multiply(p, p)
    p3 = affine_multiply(p, p2)
    p2m1 = Counter(p2)
    p2m1[ZERO_EXPONENT]-=1
    result = Counter()
    groups = (
        (p, ((1, -2), (3, -4), (5, -6))),
        (p2, ((1, -4), (3, -6))),
        (p3, ((1, -6),)),
        (p2m1, ((1, -3, 5, -6), (1, -2, 4, -6))),
    )
    for weights, paths in groups:
        for path in paths:
            coeff = ZERO_EXPONENT
            for entry in path:
                coeff = affine_add(coeff, affine_scale(phase(abs(entry)), 1 if entry>0 else -1))
            for m, w in weights.items():
                exponent = affine_add(coeff, m)
                result[exponent]+=w
                result[affine_scale(exponent, -1)]-=w
    return {m:c for m, c in result.items() if c}


def project(poly, rows):
    # Multiplying all restricted exponents by the same denominator
    # preserves their equality. Pivot columns vanish after substitution.
    common = 1
    for row in rows:
        pivot = next(i for i, a in enumerate(row) if a)
        common = lcm(common, row[pivot])
    pivots = [next(i for i, a in enumerate(row) if a) for row in rows]
    result = Counter()
    for exp, coef in poly.items():
        projected = affine_scale(exp, common)
        for pivot, row in zip(pivots, rows):
            projected = affine_add(projected, affine_scale(row, -projected[pivot]//row[pivot]))
        result[projected]+=coef
    return {m:c for m, c in result.items() if c}


def classify_zero_support(poly):
    nodes = 0
    seen = set()
    solutions = []

    def visit(basis):
        nonlocal nodes
        if basis in seen:
            return
        seen.add(basis)
        if any(row[-1]%gcd(*row[:-1]) for row in basis):
            return
        nodes+=1
        remaining = project(poly, basis)
        if not remaining:
            solutions.append(basis)
            return
        if len(basis)==AFFINE_WZERO_EXPONENTTH-1:
            return
        terms = sorted(remaining, key = lambda exponent: -abs(remaining[exponent]))
        # Choose a surviving term with fewest possible opposite-sign partners.
        best = None
        for a in terms:
            partners = []
            for b in terms:
                if (remaining[a]>0)==(remaining[b]>0):
                    continue
                together = affine_add(a, affine_scale(b, -1))
                if any(together[:-1]):
                    partners.append(together)
            if best is None or len(partners)<len(best):
                best = partners
            if not best or len(basis)==AFFINE_WZERO_EXPONENTTH-2:
                break
        for diff in best:
            if len(basis)==AFFINE_WZERO_EXPONENTTH-2:
                coordinate = next(i for i, a in enumerate(diff[:-1]) if a)
                numerator, denominator = -diff[-1], diff[coordinate]
                if numerator%denominator:
                    continue
                value = numerator//denominator
                specialized = Counter()
                for monomial, c in remaining.items():
                    specialized[monomial[-1]+monomial[coordinate]*value]+=c
                if any(specialized.values()):
                    continue
            new = reduce_rows([*map(list, basis), list(diff)])
            if AFFINE_WZERO_EXPONENTTH-1 in new:
                continue
            canonical = tuple(tuple(row) for _, row in sorted(new.items()))
            visit(canonical)

    moment = tuple(sum(c*e[i] for e, c in poly.items()) for i in range(AFFINE_WZERO_EXPONENTTH))
    assert any(moment)
    visit((tuple(primitive(list(moment))),))
    return nodes, solutions


def clean(terms):
    return {power:c for power, c in terms.items() if c}


def add(*polynomials):
    result = defaultdict(int)
    for polynomial in polynomials:
        for power, c in polynomial.items():
            result[power]+=c
    return clean(result)


def scale(p, n):
    return clean({k:n*x for k, x in p.items()})


def bar(p):
    return {-k:c for k, c in p.items()}


def shift(p, d):
    return {k+d:c for k, c in p.items()}


def multiply(p, q):
    result = defaultdict(int)
    for i, a in p.items():
        for j, b in q.items():
            result[i+j]+=a*b
    return clean(result)


def remainder(dividend, divisor):
    if not dividend:
        return {}
    divisor = shift(divisor, -min(divisor))
    current = shift(dividend, -min(dividend))
    degree = max(divisor)
    while current and max(current) >= degree:
        lead = max(current)
        scalar = Fraction(current[lead], divisor[degree])
        current = add(current, scale(shift(divisor, lead - degree), -scalar))
    return current


def product_matrix(x, y):
    return [[add(*(multiply(x[i][k], y[k][j]) for k in range(3))) for j in range(3)]
            for i in range(3)]


def tail(phases):
    one = {0:1}
    j = {-1:-1, 1:-1}
    p = add(j, {0:-1})
    q = {0:1, 1:1}
    b = multiply(j, bar(q))
    v = [[{}, one, {}], [one, {}, {}], [{}, {}, one]]
    for a in phases:
        turn = [[{}, one, {}], [p, {}, shift(b, a)], [shift(q, -a), {}, scale(p, -1)]]
        v = product_matrix(v, turn)
    return v


def main():
    nodes, leaves = classify_zero_support(reciprocity_equation())
    palindrome = [affine_add(phase(i), affine_scale(phase(7-i), -1)) for i in (1, 2, 3)]
    exceptional = set()
    for leaf in leaves:
        if set(project(dict.fromkeys(palindrome, 1), leaf)) <= {ZERO_EXPONENT}:
            continue
        assert len(leaf) == AFFINE_WZERO_EXPONENTTH-1
        assert all(row[i] == 1 for i, row in enumerate(leaf))
        exceptional.add((0, *(-row[-1] for row in leaf)))
    representatives = (
        (0, 0, 0, 0, 1, -1),
        (0, 1, 1, 1, 2, -1),
        (0, 2, 1, 1, 1, 1),
        (0, 3, 2, 2, 2, 1),
    )
    assert exceptional == {tuple(sign*a for a in phase) for sign in (-1, 1) for phase in representatives}
    print(f"{nodes} affine states, {len(leaves)} vanishing leaves, {len(exceptional)} nonpalindromic phase tuples")
    for phases in sorted(exceptional):
        row = tail(phases)[0]
        d = add({0:1}, scale(row[0], -1))
        assert d == bar(d) and sum((-1 if exponent % 2 else 1)*c for exponent, c in d.items()) == 1
        obstructions = [j+2 for j in range(2) if remainder(multiply(bar(row[1]), row[j+1]), d)]
        assert obstructions
        print(phases, f"obstructed plane columns {obstructions}")
    print("All nonpalindromic tails violate Laurent rank-one divisibility.")


if __name__ == '__main__':
    main()
