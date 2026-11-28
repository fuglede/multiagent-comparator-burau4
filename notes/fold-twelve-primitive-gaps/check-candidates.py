"""Check each finite determinant/conic survivor over the rationals."""

from collections import Counter
from fractions import Fraction
from itertools import accumulate, combinations
from math import comb, gcd, isqrt, prod
from pathlib import Path
from runpy import run_path
import sys


def projective_roots(rows):
    """Find common rational roots [alpha:beta] of three binary quadratics."""
    for left, right in combinations(rows, 2):
        a = left[1] * right[2] - left[2] * right[1]
        b = left[2] * right[0] - left[0] * right[2]
        c = left[0] * right[1] - left[1] * right[0]
        if a or b or c:
            if not a:
                return [(0, 1)] if not b else []
            return [(1, Fraction(b, a))] if b * b == a * c else []
    leading = next((row for row in rows if any(row)), None)
    assert leading is not None, "Every projective pair would pass the horizontal conditions"
    a, b, c = leading
    if not c:
        return [(0, 1), (1, Fraction(-a, b))] if b else [(0, 1)]
    discriminant = b * b - 4 * a * c
    if discriminant < 0:
        return []
    root = isqrt(discriminant)
    if root * root != discriminant:
        return []
    return [(1, Fraction(-b + value, 2 * c)) for value in sorted({root, -root})]


def wedge(heights, steps, r, s):
    return sum(
        steps[i] * steps[j] * (heights[i] ** r * heights[j] ** s - heights[i] ** s * heights[j] ** r)
        for i, j in combinations(range(6), 2)
    )


def check(source, counts):
    base = Path(__file__).resolve().parent.parent / "fold-twelve-gamma-six"
    rank_tools = run_path(str(base / "test-six-ranks.py"))
    span_limit = 200
    summaries = {}
    for line in counts.read_text().splitlines():
        order, tested, zero, passed = line.split()
        rank = tuple(map(int, order))
        assert rank not in summaries
        assert int(tested) == comb(span_limit, 5)
        assert 0 <= int(passed) <= int(zero) <= int(tested)
        summaries[rank] = (int(zero), int(passed))
    assert set(summaries) == set(rank_tools["ORDERS"])
    assert sum(zero for zero, _ in summaries.values()) == 3_161_538
    counts_by_rank = Counter()
    total = Counter()
    shape_counts = Counter()
    seen = set()
    for line in source.read_text().splitlines():
        order, *numbers = line.split()
        rank, gaps = tuple(map(int, order)), tuple(map(int, numbers))
        assert (rank, gaps) not in seen
        seen.add((rank, gaps))
        assert rank in rank_tools["ORDERS"] and len(gaps) == 5
        assert gcd(*gaps) == 1 and all(gap >= 1 for gap in gaps)
        assert sum(gaps) <= span_limit
        rows = rank_tools["summed_forms"](rank, rank_tools["pair_forms"](gaps))
        assert rank_tools["determinant"](rows) == 0
        counts_by_rank[rank] += 1
        total["modular candidates"] += 1
        sorted_heights = tuple(accumulate(gaps, initial=0))
        p = tuple(sorted_heights[i] for i in rank)
        x = [p[i] - p[i - 1] for i in range(6)]
        for a, b in projective_roots(rows):
            if any(u * a * a + v * a * b + w * b * b for u, v, w in rows):
                continue
            total["rational roots"] += 1
            y = [(a + b * h) / Fraction(prod(h - k for k in p if k != h)) for h in p]
            assert all(sum(step * height**degree for step, height in zip(y, p)) == 0 for degree in range(4))
            if not all(y):
                shape_counts["zero vertical step"] += 1
                continue
            q = tuple(accumulate(y, initial=0))[:-1]
            if len(set(q)) != 6:
                shape_counts["repeated vertical height"] += 1
                continue
            assert all(sum(step * height**degree for step, height in zip(x, q)) == 0 for degree in range(2))
            if sum(step * height**2 for step, height in zip(x, q)):
                shape_counts["nonzero opposite quadratic"] += 1
            elif sum(step * height**3 for step, height in zip(x, q)):
                shape_counts["nonzero opposite cubic"] += 1
                cubic = sum(step * height**3 for step, height in zip(x, q))
                print(order, gaps, (a, b), cubic)
            elif all(x[i] + x[i + 3] == y[i] + y[i + 3] == 0 for i in range(3)):
                shape_counts["half-turn"] += 1
            elif 2 * wedge(q, x, 0, 3) - 9 * wedge(q, x, 1, 2):
                shape_counts["nonzero opposite mixed"] += 1
            elif wedge(q, x, 0, 1) or wedge(q, x, 0, 2):
                shape_counts["nonzero opposite lower wedge"] += 1
            else:
                shape_counts["remaining"] += 1
                print("Unresolved profile", order, gaps, a, b)
    assert all(counts_by_rank[rank] == passed for rank, (_, passed) in summaries.items())
    assert total == {"modular candidates": 1524, "rational roots": 1524}
    assert shape_counts == {"nonzero opposite cubic": 3, "half-turn": 1521}
    print(dict(total))
    print(dict(shape_counts))


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
