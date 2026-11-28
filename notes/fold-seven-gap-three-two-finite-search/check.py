"""Exact coefficient and recovery controls for the finite-search reduction."""

from laurent import add, multiply, scale, shift
from scan_pairs import d, delta
from solve_pair import matrix_axes, recover


def block_budget():
    multiplier = {0: 1, 1: -2, 2: 1}
    short = multiply(multiplier, delta)
    long = multiply(d, short)
    constant = scale(multiply(multiplier, multiply(d, d)), -1)
    assert [(min(f), max(f)) for f in (short, long, constant)] == [
        (-2, 4), (-3, 5), (-2, 4)
    ]

    def weight(f):
        return sum(coefficient**2 for coefficient in f.values())

    assert tuple(map(weight, (short, long, constant))) == (4, 10, 6)
    # For a single overlap, the other block adds its independent weight.
    pairs = ((short, constant, long, -6, 6),
             (long, constant, short, -7, 7),
             (long, short, constant, -7, 7))
    for x, y, isolated, lo, hi in pairs:
        assert max(weight(add(shift(x, k), y)) + weight(isolated)
                   for k in range(lo, hi+1)) <= 28
    assert 8+4+256 < 17**2
    assert 2**40 < 17**29


def recovery_controls():
    for r, c in ((2, 2), (4, -9), (11, -16), (28, 7)):
        expected = {
            ((r, -c, 0), (r, -r), (0,)),
            ((-c, 0, -c-r), (0,), (-c-r, c+r)),
        }
        axes = list(matrix_axes(r, c, include_units=True))
        assert len(axes) == 2
        assert {result for G in axes for result in recover(r, c, G, 0)} == expected
        assert all(not list(recover(r, c, G, 2)) for G in axes)
        assert not list(matrix_axes(r, c, include_units=False))
    print("Recovered both unit-axis baselines for four fixed pairs and excluded their nonsimple splits.")


if __name__ == "__main__":
    block_budget()
    recovery_controls()
