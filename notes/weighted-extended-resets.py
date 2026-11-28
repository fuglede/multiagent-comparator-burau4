"""Check the weighted Laurent coefficients used in weighted-extended-resets.md."""

import argparse
from pathlib import Path
import runpy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arithmetic", type=Path, default=Path("notes/free-group-ping-pong.py"))
    args = parser.parse_args()
    ops = runpy.run_path(str(args.arithmetic))
    monomial = ops["monomial"]
    product = ops["product"]
    shift = ops["shift"]
    matrix = ops["mat"]
    identity = ops["identity"]
    first = ops["h"]
    positive = product(first, first, ops["turn"])
    negative = ops["square_negative"]

    basis = matrix((1, 0, 0), (0, monomial(2), monomial(3)), (0, monomial(2), 0))
    inverse = matrix((1, 0, 0), (0, 0, monomial(-2)),
                     (0, monomial(-3), monomial(-3, -1)))
    assert product(inverse, basis) == product(basis, inverse) == identity

    def normalize(scale, *factors):
        result = shift(product(inverse, *factors, basis), scale)
        assert all(ops["column_min"](result, k) >= 0 for k in range(3))
        return result

    def coefficient(data, degree):
        return tuple(tuple(entry.get(degree, 0) for entry in row) for row in data)

    w = normalize(3, negative, negative, negative)
    r = normalize(3, first, first, negative, negative)
    p = normalize(2, positive)
    v = normalize(3, positive, negative)
    n = normalize(3, first, first, negative)
    y = normalize(1, first)

    # Constant, linear, and quadratic matrices. Each acts on all polynomial
    # remainders by coefficient convolution.
    assert coefficient(w, 0) == ((1, 0, 0), (1, 1, 0), (1, 1, 0))
    assert coefficient(w, 1) == ((-2, 0, 0), (-3, -1, 0), (-2, 0, 0))
    assert coefficient(w, 2)[0] == (2, -1, 0)

    assert coefficient(r, 0) == ((0, 1, 0), (-1, 0, 0), (-1, 0, 0))
    assert coefficient(r, 1) == ((0, -1, 0), (1, -1, 0), (1, -1, 0))
    assert coefficient(r, 2)[0] == (0, 1, 0)

    assert coefficient(p, 0) == ((-1, 0, 0), (-1, 0, 0), (-1, 0, 0))
    assert coefficient(p, 1) == ((1, 0, 0), (1, 0, 0), (1, 0, 0))
    assert coefficient(p, 2)[0] == (-1, 1, 0)
    difference = tuple(ops["add"](second, {i: -c for i, c in first.items()})
                       for first, second in zip(p[0], p[1]))
    assert difference == ({}, monomial(4, -1), monomial(3, -1))

    assert coefficient(v, 0) == ((1, 0, 0), (1, 0, 0), (1, 0, 0))
    assert coefficient(v, 1) == ((-1, 1, 0), (-1, 1, 0), (-1, 1, 0))
    assert coefficient(v, 2)[:2] == ((1, -2, 0), (0, -2, 0))

    assert coefficient(n, 0) == ((-1, 0, 0), (0, 0, 0), (0, 0, 0))
    assert coefficient(n, 1) == ((1, -1, 0), (1, 0, 0), (1, 0, 0))
    assert coefficient(n, 2)[1] == (-1, 0, 0)
    assert coefficient(n, 3)[1] == (1, -1, 0)

    assert coefficient(y, 0) == ((-1, 0, 0), (0, 0, 0), (0, 0, 0))
    assert coefficient(y, 1) == ((0, 0, 0), (0, 1, 0), (0, 1, 0))
    assert coefficient(y, 2)[1] == (0, -1, 1)

    # The formerly obstructive two-loss example Q · H²M² · H²Q.
    # Insert W^j between the rotation and final reset to vary the loss example.
    seed = matrix((1,), (1,), (0,))
    for count in range(9):
        borderline = product(r, y, y, p, seed)
        for _ in range(count):
            borderline = product(w, borderline)
        assert coefficient(borderline, 0) == ((0,), (1,), (1,))
        assert coefficient(borderline, 1)[0] == (0,)
        assert coefficient(borderline, 2)[0] == (-1 - count,)
        result = product(p, borderline)
        assert coefficient(result, 0) == coefficient(result, 1) == ((0,), (0,), (0,))
        assert coefficient(result, 2)[:2] == ((2 + count,), (2 + count,))

    print("Verified all weighted coefficients and nine exact two-loss orbits.")


if __name__ == "__main__":
    main()
