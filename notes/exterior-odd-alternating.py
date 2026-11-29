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


def reset_group(b, pairs):
    assert pairs[-1][0] == 0 and all(k_high > 0 for k_high, _ in pairs[:-1])
    sigma = sign(b)
    chart = mat((0, 1, 0), (0, -1, 1), (1, monomial(1, -sigma), sigma))
    inverse = mat(({0: -sigma, 1: sigma}, -sigma, 1), (1, 0, 0), (1, 1, 0))
    group = product(chart, weighted_product(b, pairs), inverse)
    quotient, remainder = divmod(len(pairs)-1, 3)
    delayed = int(remainder == 1)
    weights = (0, 1, 2)
    reweighted = tuple(tuple(
        {2*degree+weights[j]-weights[i]-delayed: coeff for degree, coeff in entry.items()}
        for j, entry in enumerate(row)) for i, row in enumerate(group))
    assert all(degree >= 0 for row in reweighted for entry in row for degree in entry)
    leading = constants(reweighted)
    assert leading[2] == (0, 0, 0)
    unit = sign(len(pairs)+quotient+(remainder != 0))
    expected = ((0, unit), (unit, 0)) if delayed else ((unit, 0), (0, 0))
    assert tuple(row[:2] for row in leading[:2]) == expected
    return reweighted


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
    rotated = obstructed[1:]+obstructed[:1]
    groups = [reset_group(0, rotated[i:i+2]) for i in range(0, len(rotated), 2)]
    assert constants(product(*reversed(groups)))[0][1] != 0
    for r in (0, 1, 2, 3, 4, 7):
        reset_group(-1, ((2, 1),)*r+((0, 2),))
    print('Checked the leading plane, reset gaps, and the half-order repair.')
