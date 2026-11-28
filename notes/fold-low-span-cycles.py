"""Replay the small integral norm and valuation cases for a six-edge cycle."""

from fractions import Fraction
from itertools import product


def product_coeffs(left, right):
    result = {}
    for i, a in left.items():
        for j, b in right.items():
            result[i + j] = result.get(i + j, 0) + a * b
    return {i: a for i, a in result.items() if a}


def norm(poly):
    return product_coeffs(poly, {-i: a for i, a in poly.items()})


def residual(s, a, b, c):
    p = s - 1
    return c*c*p*p + a*a + b*b + a*b*s + c*p*(a*s + 2*b)


residue_candidates = []
for a, b, c in product(range(-2, 3), range(-2, 3), range(1, 5)):
    if a + c == 0 or a*a + a*b + b*b > 1:
        continue
    if all(residual(s, a, b, c) <= Fraction(4, 3)
           for s in (Fraction(1, 2), Fraction(3, 2))):
        residue_candidates.append((a, b, c))
assert residue_candidates == [(0, 0, 1), (0, 0, 2)]

p = {-1: 1, 0: -1, 1: 1}
p2 = product_coeffs(p, p)
p4 = product_coeffs(p2, p2)
small_norm = {i: p4.get(i, 0) - p2.get(i, 0) + (i == 0) for i in range(-4, 5)}
assert tuple(small_norm[i] for i in (4, 3, 0)) == (1, -4, 17)
assert all(norm(dict(enumerate((1, x, y, z, 1)))) != small_norm
           for x, y, z in product(range(-4, 5), repeat=3))
L = {i: (i == 0) - 2*v for i, v in p2.items()}
assert len(L) == 5

survivors = []
for e1, e2, e3, e4 in product((0, 1), repeat=4):
    if sum((e1, e2, e3, e4)) < 2:
        continue
    at_two = [e2+e1, e4+e3, e4+e1]
    at_p = [1-e4+e2+e1, e4+e3+1-e1, e4+1-e3+1-e2+e1]
    if all(v.count(min(v)) != 1 for v in (at_two, at_p)):
        survivors.append((e1, e2, e3, e4))
assert survivors == [(0, 1, 1, 1), (1, 0, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)]
print("Verified the low-span norm classification and all small-turn valuation patterns.")
