"""A weighted path of two reversing involutions for the four-strand arc."""

from collections import Counter
from pathlib import Path
from runpy import run_path

source = run_path(str(Path(__file__).with_name("arc-pair-search.py")))


def move(x, cut, period, shift):
    if x < cut or x >= cut + period:
        return x
    return cut + (x - cut + shift) % period


def cap_sign(x, y):
    assert x != y
    return 1 if x < y else -1


def meander_terms(parameters):
    a, b, c, d, h = parameters
    k = a + b - h
    band_left = min(k, 2 * b - k)
    band_right = c + d - h
    left_shift = a - k if k <= b else k - b
    right_shift = c - band_right
    left_count = h // 2
    vertex = (c - 1) // 2
    finish = h - 1 - (d - 1) // 2
    height = 0
    visited = set()
    crossings = []
    for step in range(left_count):
        if vertex in visited:
            return None
        visited.add(vertex)
        left_band = vertex < band_left // 2 or vertex >= h - band_left // 2
        after = move(vertex, band_left // 2, h - band_left, left_shift)
        across = h - 1 - after
        if across in visited:
            return None
        visited.add(across)
        sign = cap_sign(vertex, across)
        deck = sign * (2 if left_band else 1)
        if not left_band:
            lane = 2 * vertex + 1
            if k <= b and lane < 2 * b - k:
                offset, orientation = 1, 1
            elif k > b and lane >= 2 * h - k:
                offset, orientation = -1, 1
            else:
                offset, orientation = 0, -1
            crossings.append((min(height, height + deck) + offset, sign * orientation))
        height += deck
        if step + 1 == left_count:
            return crossings if across == finish and len(visited) == h else None
        right_band = after < band_right // 2 or after >= h - band_right // 2
        vertex = move(after, band_right // 2, h - band_right, right_shift)
        if vertex == across:
            return None
        height += cap_sign(vertex, across) * (2 if right_band else 1)
    raise AssertionError("Invalid return budget")


def first_left_level(weights, path):
    height = 0
    for port, index in path:
        if port == (14, 1):
            assert index == weights[2]
            return height
        before, sign, after = source["EVENTS"].get(port, (0, 0, 0))
        assert sign == 0
        height += before + after
    raise AssertionError("No left turn in the boundary path")


def replay(parameters, intersections):
    weights = source["track_weights"](*parameters)
    terms = meander_terms(parameters)
    direct = source["arc_polynomial"](weights, intersections)
    assert (terms is None) == (direct is None), (parameters, terms, direct)
    if terms is not None:
        shift = first_left_level(weights, source["boundary_path"](weights))
        assert len(terms) == intersections
        expected = source["coefficients"]((degree + shift, sign) for degree, sign in terms)
        assert expected == direct, (parameters, shift, expected, direct)
    return terms


def main():
    counts = Counter()
    for n in range(2, 27, 2):
        for parameters in set(source["representative_weights"](n)):
            if source["eligible"](parameters, n):
                counts["eligible"] += 1
                if replay(parameters, n) is not None:
                    counts["connected"] += 1
    for n, weights, low, high, norm in (
        (78, (132, 24, 77, 111, 156), -2, 10, 38),
        (78, (138, 18, 87, 125, 156), 0, 12, 38),
        (86, (190, 18, 97, 139, 172), 0, 14, 28),
    ):
        terms = replay(weights, n)
        polynomial = source["coefficients"](terms)
        assert min(d for d, _ in terms) == low and max(d for d, _ in terms) == high
        assert low not in polynomial and high not in polynomial
        assert sum(v * (-1 if d % 2 else 1) for d, v in polynomial.items()) == 0
        assert sum(map(abs, polynomial.values())) == norm
        counts["extreme fixtures"] += 1
    print(dict(counts))


if __name__ == "__main__":
    main()
