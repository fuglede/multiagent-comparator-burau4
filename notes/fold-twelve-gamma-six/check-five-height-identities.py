#!/usr/bin/env python3
"""Replay the exact arithmetic in the five-height paper proof."""
from fractions import Fraction as Q
from itertools import accumulate, combinations
from math import prod


class Polynomial:
    def __init__(self, terms):
        self.terms = {m: c for m, c in terms.items() if c}

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Polynomial) else Polynomial({(0, 0): Q(value)})

    def __add__(self, other):
        terms = self.terms.copy()
        for m, c in self.coerce(other).terms.items():
            terms[m] = terms.get(m, 0) + c
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        terms = {}
        for (i, j), c in self.terms.items():
            for (k, l), d in self.coerce(other).terms.items():
                m = (i + k, j + l)
                terms[m] = terms.get(m, 0) + c * d
        return Polynomial(terms)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * Q(1, other)

    def __pow__(self, exponent):
        return prod([self] * exponent)

    def __eq__(self, other):
        return self.terms == self.coerce(other).terms


def check_short():
    z = Polynomial({(1, 0): 1})
    h = Polynomial({(0, 1): 1})
    x = (z + 1) / 2
    r = 1 - x
    j = x * (x - 1)
    root_sum = (11 - 14 * x) / 4
    constant = 7 * (x - 1) * (18 * x - 11) / 44
    a = 3 * z / 4
    d = 4 * j / 11
    delta = a * a - 4 * d
    k = 11 * h
    quadr = h * h + a * h + d

    factor0 = 18 * x - 7
    factor1 = 18 * x - 11
    b0 = 7 * (x - 1) * factor1 / 44
    b1 = 7 * x * factor0 / 44
    bx = factor0 * factor1 / 44
    assert (1 - x) * b0 + x * b1 + x * (x - 1) == bx
    assert 1 - b1 + b0 == root_sum
    assert (r + h) ** 2 - root_sum * (r + h) + constant == quadr
    assert delta == (35 * z * z + 64) / 176
    assert delta - Q(121, 324) == (35 * (z * z - Q(4, 81))) / 176

    def fixed_moment(degree):
        return -(r + h) * (-11) ** degree + x * (18 * x - 18) ** degree + r * (18 * x - 11) ** degree

    u = fixed_moment(2)
    v = fixed_moment(3)
    assert fixed_moment(1) == k
    assert u == 72 * j - 121 * h
    assert v == 1331 * h - j * (1674 - 972 * r)
    residual = (4 * k * v - 3 * u * u) * delta - k ** 4
    factored = 6 * j * (121 - 324 * delta) * (8 * j + 11 * z * h)
    assert residual - factored == 14641 * quadr * (a * h - 3 * d - h * h)
    assert 64 * j * j + 121 * z * z * (-6 * j / 11 + d) == j * (-6 * z * z - 16)
    print("Short spacing: exact residual factorization and excluded roots verified")


def check_opposite():
    z = Polynomial({(1, 0): 1})
    m = Polynomial({(0, 1): 1})
    a, b = (z + 1) / 2, (z - 1) / 2
    e = m + Q(1, 2) - a
    s, t = a - e, b - e
    p, q = -a * (e + 2 * b / 9), -b * (e + 2 * a / 9)
    resultant = -2 * a * b / 9
    gap_a, gap_b = s * s - 4 * p, t * t - 4 * q
    n = m - 7 * z / 18
    assert q - p == e
    assert resultant == p + e * s + e * e
    assert gap_a == (m + Q(1, 2)) ** 2 + 2 * (z * z - 1) / 9
    assert gap_b == (m - Q(1, 2)) ** 2 + 2 * (z * z - 1) / 9
    assert b * b * (s * a - 2 * p) + a * a * (-t * b + 2 * q) == a * b * (-m + z / 18)
    h3_times_b_squared = (
        a * a * b * b * (gap_a - gap_b)
        - 2 * resultant * (b * b * (s * a - 2 * p) + a * a * (-t * b + 2 * q))
        - 3 * resultant * resultant * (b * b - a * a)
    )
    assert h3_times_b_squared == 14 * a * a * b * b * (9 * m + z) / 81
    assert e + 2 * b / 9 == n - Q(1, 9)
    assert e + 2 * a / 9 == n + Q(1, 9)
    gap_residual = (n - Q(1, 9)) ** 2 * gap_a - (n + Q(1, 9)) ** 2 * gap_b
    substituted = sum(c * z ** i * (-z / 9) ** j for (i, j), c in gap_residual.terms.items())
    assert substituted == 5 * z * (1 - z * z) / 1458

    def wedge(heights, steps, r, s):
        return sum(steps[i] * steps[j] * (heights[i] ** r * heights[j] ** s
                   - heights[i] ** s * heights[j] ** r)
                   for i, j in combinations(range(6), 2))

    def moments(heights, steps):
        return [sum(step * height ** k for height, step in zip(heights, steps)) for k in range(4)]

    for orientation in (1, -1):
        j, k = (Q(1, 6), Q(1, 3))[::orientation]
        u, v = (Q(-1, 3), Q(-1, 6))[::orientation]
        heights = (Q(0), j, k, Q(0), u, v)
        weights = {p: 1 / prod(p - q for q in set(heights) if q != p) for p in set(heights)}
        U = weights[j] * weights[k] * (k - j)
        V = weights[u] * weights[v] * (v - u)
        A1 = j * weights[j] + k * weights[k]
        delta = (weights[0] - (U + V) / A1) / 2
        ys = (delta, weights[j], weights[k], weights[0] - delta, weights[u], weights[v])
        xs = tuple(heights[i] - heights[i - 1] for i in range(6))
        vert = (Q(0), *accumulate(ys[:-1]))
        assert all(xs) and all(ys)
        assert moments(heights, ys) == moments(vert, xs) == [0] * 4
        assert wedge(heights, ys, 0, 1) == wedge(heights, ys, 0, 2) == 0
        assert 2 * wedge(heights, ys, 0, 3) - 9 * wedge(heights, ys, 1, 2) == 0
        values = wedge(vert, xs, 0, 3), wedge(vert, xs, 1, 2)
        assert values == (-577368, -157464)
        print(f"Opposite spacing, orientation {orientation:+d}: swapped mixed value {2 * values[0] - 9 * values[1]}")


if __name__ == "__main__":
    check_short()
    check_opposite()
