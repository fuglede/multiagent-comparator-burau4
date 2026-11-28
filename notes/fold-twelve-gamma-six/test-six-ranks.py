#!/usr/bin/env python3
from collections import Counter
from itertools import accumulate, combinations, permutations, product
from random import Random
from math import prod

PAIRS = tuple(combinations(range(6), 2))


def canonical(order):
    reflected = tuple(5 - k for k in order)
    index = reflected.index(0)
    reflected = reflected[index:] + reflected[:index]
    return min(order, order[:1] + order[:0:-1], reflected, reflected[:1] + reflected[:0:-1])


ORDERS = [ (0, *p) for p in permutations(range(1, 6)) if canonical((0, *p)) == (0, *p) ]


def determinant(rows):
    (a,b,c), (d,e,f), (g,h,i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def pair_forms(gaps):
    heights = (0, *accumulate(gaps))
    pair = {}
    for i, j in PAIRS:
        x, y = heights[i], heights[j]
        remaining = [k for k in range(6) if k not in (i, j)]
        weight = (-1) ** (i + j) * prod(heights[l] - heights[k] for k, l in combinations(remaining, 2))
        pair[i, j] = tuple(tuple(weight * moment * numerator for numerator in (1, x+y, x*y))
                           for moment in (1, x+y, 2*x*x-7*x*y+2*y*y))
    return pair


def summed_forms(order, pair):
    forms = [[0] * 3 for _ in range(3)]
    for i, j in combinations(order, 2):
        sign = 1
        if i > j:
            sign = -1
            i, j = j, i
        for k, row in enumerate(pair[i, j]):
            for l, value in enumerate(row):
                forms[k][l] += sign * value
    return forms


def main():
    signs = {o: {} for o in ORDERS}
    rng = Random(42)
    profiles = [
        *product(range(1, 4), repeat=5),
        *(tuple(rng.randint(1, 100) for _ in range(5)) for _ in range(500)),
        (1, 100, 1, 100, 100),
        (1, 100, 1, 1, 100),
        (100, 100, 1, 1, 1),
    ]
    for gaps in profiles:
        pf = pair_forms(gaps)
        for order in ORDERS:
            sign = (d := determinant(summed_forms(order, pf)))
            sign = (d > 0) - (d < 0)
            signs[order].setdefault(sign, gaps)
    counts = Counter(tuple(sorted(values)) for values in signs.values())
    changing = {order for order, options in signs.items() if -1 in options and 1 in options}
    assert len(ORDERS) == 38 and len(changing) == 28
    print(len(ORDERS), counts)
    for order in sorted(changing):
        options = signs[order]
        print(''.join(map(str, order)), options[-1], options[1])


if __name__ == '__main__':
    main()
