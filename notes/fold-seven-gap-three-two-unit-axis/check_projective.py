"""Exact controls for the leading plane trace of cyclic vertex words."""
from collections import Counter
from itertools import product


def add(*polynomials):
    result = Counter()
    for polynomial in polynomials:
        result.update(polynomial)
    return {degree: c for degree, c in result.items() if c}


def scale(poly, scalar):
    return {degree: scalar*c for degree, c in poly.items() if scalar*c}


def multiply(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            result[i+j] += a*b
    return {degree: c for degree, c in result.items() if c}


def bar(poly):
    return {-degree: c for degree, c in poly.items()}


def shift(poly, exponent):
    return {degree+exponent: c for degree, c in poly.items()}


one = {0: 1}
s = {1: -1, -1: -1}
p = add(s, {0: -1})
q = {0: 1, 1: 1}
b = multiply(s, bar(q))


def plane_product(left, right):
    return [[add(*(multiply(a, b) for a, b in zip(row, column)))
             for column in zip(*right)] for row in left]


def plane_trace(interiors):
    matrix = [[one, {}], [{}, one]]
    for exponent in interiors:
        factor = [[shift(p, exponent), shift(b, exponent)], [q, scale(p, -1)]]
        matrix = plane_product(matrix, factor)
    return add(matrix[0][0], matrix[1][1])


def main():
    checked = 0
    for size in (2, 4, 6):
        for interiors in product((-2, -1, 1, 2), repeat=size):
            trace = plane_trace(interiors)
            upper = size + sum(max(n, 0) for n in interiors)
            lower = -size + sum(min(n, 0) for n in interiors)
            leading = (-1)**sum(n > 0 for n in interiors)
            assert (max(trace), min(trace), trace[upper]) == (upper, lower, leading)
            unit_count = sum(abs(n) == 1 for n in interiors)
            assert trace.get(upper-1, 0) == leading*(size-unit_count)
            if unit_count == size:
                transitions = sum(a < 0 < b for a, b in zip(interiors, interiors[1:]+interiors[:1]))
                assert trace.get(upper-2, 0) == -leading*transitions
            checked += 1
    # B=TS at z=1. The initial swap in P=SB^r exchanges the first
    # two coordinates of the column, so compare the first and third.
    deck_at_one = ((0, 1, 0), (-3, 0, -4), (2, 0, 3))
    column = (1, 0, 0)
    for r in range(11):
        assert column[0] == 1-r*r and column[2] == r*(r+1)
        column = tuple(sum(a*b for a, b in zip(row, column)) for row in deck_at_one)
    print(f'{checked} exact cyclic plane traces and 11 connector specializations passed.')


if __name__ == '__main__':
    main()
