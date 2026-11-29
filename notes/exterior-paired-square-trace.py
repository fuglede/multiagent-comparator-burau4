"""Check the continued-fraction transfer for paired negative intervals."""

from pathlib import Path
from runpy import run_path

square = run_path(str(Path(__file__).with_name('exterior-square-trace.py')))
H, M, K, Q, product, shift, coefficient, add = (
    square[name] for name in ('H', 'M', 'K', 'Q', 'product', 'shift', 'coefficient', 'add'))
J, mat, monomial = (square['parity'][name] for name in ('J', 'mat', 'monomial'))
basis, inverse_numerator = square['basis'], square['inverse_numerator']
square_power, scalar_pair, change_sign = (
    square[name] for name in ('square_power', 'scalar_pair', 'change_sign'))
identity = square['identity']


def raw_interval(a, r, pairs):
    positive = K if a == -1 else product(*([H]*a), Q)
    layers = [product(J, square_power(j*3), J) for j in pairs]
    return product(*layers, square_power(r), positive)


def normalization(a, r, pairs):
    k, _ = scalar_pair(a, r)
    return a+2+r+sum(3*j+1 for j in pairs)-k, a+1+(r % 3)


def weighted_matrix(matrix, scale, sign_power):
    numerator = product(inverse_numerator, shift(matrix, scale), basis)
    if sign_power % 2:
        numerator = change_sign(numerator)
    weighting = (1, 0, 0)
    return tuple(tuple({k+weighting[j]-weighting[i]: v for k, v in entry.items()}
                       for j, entry in enumerate(row)) for i, row in enumerate(numerator))


def weighted_leading(matrix, scale, sign_power):
    weighted = weighted_matrix(matrix, scale, sign_power)
    assert all(k >= 0 for row in weighted for entry in row for k in entry)
    return coefficient(weighted, 0)


def expected_lead(a, r, pairs):
    k, c = scalar_pair(a, r)
    if k == 0:
        return ((c, -c, 0), (0, 0, 0), (0, 0, 0))
    m, e, p = c-1, int(a == -1), int(bool(pairs))
    return ((m, -m, -e), (-1, 1, 0), (p, -p, 0))


def check_factors():
    examples = ((-1, 0, ()), (-1, 1, ()), (-1, 1, (0,)),
                (-1, 4, (0, 1)), (-1, 2, (2,)), (0, 2, (2,)),
                (3, 5, (1, 3)), (1, 1, (0, 1)), (2, 0, (1,)))
    for a, r, pairs in examples:
        lead = weighted_leading(raw_interval(a, r, pairs), *normalization(a, r, pairs))
        assert lead == expected_lead(a, r, pairs)


def check_product(factors):
    matrices = [raw_interval(*factor) for factor in factors]
    weights = [normalization(*factor) for factor in factors]
    matrix = product(*matrices[::-1])
    scale, sign = (sum(values) for values in zip(*weights))
    return matrix, weighted_leading(matrix, scale, sign), scale


def check_first_jet():
    incoming = mat((1,), (1,), (monomial(1),))
    for r in (1, 4, 7):
        for pairs in ((), (0,), (1, 3)):
            weighted = weighted_matrix(raw_interval(-1, r, pairs), *normalization(-1, r, pairs))
            out = product(weighted, incoming)
            assert coefficient(out, 0) == ((0,), (0,), (0,))
            assert coefficient(out, 1) == ((-1,), (0,), (0,))
            if not pairs:
                assert coefficient(weighted, 0)[2] == (0, 0, 0)
                assert coefficient(weighted, 1)[2] == coefficient(weighted, 0)[1]


def half_weight_group(factors):
    to_plane = mat((1, 1, 0), (0, 1, 0), (0, monomial(1), 1))
    from_plane = mat((1, -1, 0), (0, 1, 0), (0, monomial(1, -1), 1))
    data = [normalization(*factor) for factor in factors]
    scale, sign = (sum(values) for values in zip(*data))
    raw = product(*(raw_interval(*factor) for factor in factors[::-1]))
    plane_matrix = product(from_plane, weighted_matrix(raw, scale, sign), to_plane)
    assert all(k >= 2 for entry in plane_matrix[2] for k in entry)
    v, w = coefficient(plane_matrix, 0)[0][0], coefficient(plane_matrix, 0)[1][0]
    delay = int(v == 0)
    weights = (1, 0, 2)
    half = tuple(tuple({2*k+weights[j]-weights[i]-delay: x for k, x in entry.items()}
                       for j, entry in enumerate(row)) for i, row in enumerate(plane_matrix))
    assert all(k >= 0 for row in half for entry in row for k in entry)
    constant = coefficient(half, 0)
    assert constant[2] == (0, 0, 0)
    pair = tuple(row[:2] for row in constant[:2])
    assert pair == (((0, w), (w, 0)) if delay else ((v, 0), (0, 0)))
    return half, delay


def check_half_order_repair():
    short = ((-1, 1, (0,)), (-1, 1, ()))
    long = ((-1, 4, (1,)), (-1, 1, (0,)), (-1, 4, ()))
    first, first_delay = half_weight_group(short)
    second, second_delay = half_weight_group(long)
    assert first_delay == second_delay == 1
    assert any(any(row) for row in coefficient(product(second, first), 0))
    _, delay = half_weight_group(((-1, 4, ()),))
    assert delay == 0


if __name__ == '__main__':
    check_factors()
    matrix, lead, scale = check_product(((-1, 1, (0, 1)), (-1, 4, (0,))))
    assert any(any(row) for row in lead)
    assert sum(lead[i][i] for i in range(3)) == 0
    trace = add(*(matrix[i][i] for i in range(3)))
    assert not trace.get(-scale, 0)
    matrix, lead, scale = check_product(((-1, 1, ()), (-1, 1, (0,)))*2)
    assert not any(any(row) for row in lead)
    assert min(k for row in matrix for entry in row for k in entry) < 0
    check_first_jet()
    check_half_order_repair()
    print('Checked the paired transfers, a trace tie, and the half-order repair.')
