"""Exact checks of the leading plane for alternating adjacent positive magnitudes."""

from pathlib import Path
from runpy import run_path

odd_runs = run_path(str(Path(__file__).with_name('exterior-odd-unit-trace.py')))
mat, product, shift, monomial, raw_interval, sign = (
    odd_runs[name] for name in ('mat', 'product', 'shift', 'monomial', 'raw_interval', 'sign'))
basis, inverse_numerator = odd_runs['basis'], odd_runs['inverse_numerator']


def weighted_product(b, pairs):
    change = mat((monomial(b+1), 0, 0), (0, monomial(-1), -1), (0, 0, monomial(1, -1)))
    inverse = mat((monomial(-b-1), 0, 0), (0, monomial(1), -1), (0, 0, monomial(-1, -1)))
    letters = [raw_interval(a, k) for k_high, k_low in pairs
               for a, k in ((b+1, k_high), (b, k_low))]
    pole_scale = sum(k_high+k_low+1 for k_high, k_low in pairs)
    return product(change, inverse_numerator, shift(product(*reversed(letters)), pole_scale),
                   basis, inverse)


def leading_pair(b, k_high):
    sigma = sign(b)
    return mat((0, -sigma, 0), (sigma, 1, int(k_high == 0)), (0, 1, 0))


def constants(matrix):
    return tuple(tuple(entry.get(0, 0) for entry in row) for row in matrix)


def check_product(b, pairs):
    actual = weighted_product(b, pairs)
    assert all(degree >= 0 for row in actual for entry in row for degree in entry)
    factor_leads = [leading_pair(b, k_high) for k_high, _ in pairs]
    expected = constants(product(*reversed(factor_leads)))
    assert constants(actual) == tuple(tuple(sign(len(pairs))*entry for entry in row)
                                     for row in expected)
    return any(any(row) for row in expected)


if __name__ == '__main__':
    for b in (-1, 0, 1, 4):
        for k_high, k_low in ((0, 0), (0, 3), (1, 0), (2, 1), (4, 2)):
            assert check_product(b, ((k_high, k_low),))
        assert check_product(b, ((0, 0), (0, 1), (0, 3), (0, 0)))
        assert check_product(b, ((1, 0), (2, 1), (4, 0), (2, 0)))
        # Both vanishing cyclic gaps touch the initial reset.
        assert check_product(b, ((0, 0), (1, 0), (0, 0), (1, 0)))
    # Three vanishing gaps cannot all touch a single reset.
    obstructed = ((0, 1), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0))
    for cut in range(len(obstructed)):
        assert not check_product(0, obstructed[cut:]+obstructed[:cut])
    print('Checked the leading plane, both uniform families, and reset gaps.')
