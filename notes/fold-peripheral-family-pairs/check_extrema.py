"""Independently replay the exact zero classifications via minimum supports."""

from itertools import combinations
from time import monotonic

import family_pairs as pairs

arith = pairs.affine


def exhaustive(terms, size):
    def visit(terms, base, basis):
        if not terms:
            yield base, basis
            return
        minima = {}
        for slope, degree in terms:
            minima[slope] = min(degree, minima.get(slope, degree))
        for (left, a), (right, b) in combinations(minima.items(), 2):
            normal = tuple(x - y for x, y in zip(left, right))
            relation = arith['integer_hyperplane'](normal, b - a)
            if relation is None:
                continue
            start, directions = relation
            restricted = arith['restrict'](terms, start, directions)
            next_base = arith['add'](base, arith['combine'](start, basis, size))
            next_basis = tuple(arith['combine'](v, basis, size) for v in directions)
            yield from visit(restricted, next_base, next_basis)

    origin = (0,) * size
    basis = tuple(arith['unit'](size, i) for i in range(size))
    found = {}
    for base, directions in visit(terms, origin, basis):
        key = arith['rref']([direction + (0,) for direction in directions] + [base + (1,)])
        found.setdefault(key, (base, directions))
    maximal = []
    for key, value in sorted(found.items(), key=lambda item: -len(item[0])):
        if any(all(arith['lies_in_span'](row, other) for row in key) for other, _ in maximal):
            continue
        maximal.append((key, value))
    return maximal


def main():
    original = arith['solve']
    checked = 0

    def verify(terms, size):
        nonlocal checked
        expected = original(terms, size)
        optimal = exhaustive(terms, size)
        assert {key for key, _ in expected} == {key for key, _ in optimal}
        checked += 1
        return expected

    arith['solve'] = verify
    then = monotonic()
    pairs.main()
    print(f'Cross-checked {checked:,} exact affine zero unions in {monotonic()-then:.2f} seconds.')


if __name__ == '__main__':
    main()
