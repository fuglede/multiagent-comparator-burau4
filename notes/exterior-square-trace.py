"""Exact first terms and short trace products with arbitrary positive turns."""

from pathlib import Path
from runpy import run_path

parity = run_path(str(Path(__file__).with_name('exterior-parity-trace.py')))
H, M, K, Q, mat, product, shift = (
    parity[name] for name in ('H', 'M', 'K', 'Q', 'mat', 'product', 'shift'))
basis, inverse_numerator = parity['basis'], parity['inverse_numerator']
add, multiply, monomial, coefficient = (
    parity[name] for name in ('add', 'multiply', 'monomial', 'coefficient'))
identity = mat((1, 0, 0), (0, 1, 0), (0, 0, 1))
row = mat((1, {1: -1, 3: -1}, monomial(3, -1)))


def change_sign(matrix):
    return tuple(tuple({k: -v for k, v in entry.items()} for entry in line) for line in matrix)


def source_column(a):
    sign = -1 if a % 2 else 1
    return mat((1,), (monomial(a+1, sign),), (monomial(2*a+3, -1),))


def square_power(r):
    return product(*([M]*r)) if r else identity


def normalized_numerator(r):
    out = product(inverse_numerator, shift(square_power(r), r), basis)
    return change_sign(out) if r % 3 % 2 else out


def scalar_pair(a, r):
    m, remainder = divmod(r, 3)
    if a >= 0:
        return (1, m+1+int(a == 0)) if remainder == 2 else (0, 1)
    if remainder == 1:
        return 1, m+1
    return 0, 1 if remainder == 0 else -1


def check_scalars():
    for a in (-1, 0, 1, 4):
        for r in (0, 1, 2, 3, 4, 5, 8):
            order, lead = scalar_pair(a, r)
            scalar = product(row, normalized_numerator(r), source_column(a))[0][0]
            assert min(scalar) == order and scalar[order] == lead


def check_unit_errors():
    unit = product(inverse_numerator, shift(K, 1), basis)
    approximate = product(source_column(-1), row)
    residual = tuple(tuple(add(entry, {k: -v for k, v in term.items()})
                           for entry, term in zip(line, approximation))
                     for line, approximation in zip(unit, approximate))
    assert coefficient(residual, 0) == ((0, 0, 0), (0, 0, 0), (0, 0, 0))
    assert coefficient(residual, 1) == ((0, 0, 0), (0, 0, 0), (0, -1, 0))
    assert all(not entry for entry in residual[0])
    for r in (1, 2, 3, 4, 5, 6):
        after = product(normalized_numerator(r), residual)
        assert all(k >= 2 for line in after for value in line for k in value)
        x, y = ((0, -1), (-1, 0), (-1, 1))[r % 3]
        assert coefficient(after, 2) == ((0, 0, x), (0, 0, y), (0, 0, 0))


def check_product(factors):
    matrices = []
    scale, sign_power, expected_order, lead = 0, 0, 0, 1
    for a, r in factors:
        turn = K if a == -1 else product(*([H]*a), Q)
        matrices.append(product(square_power(r), turn))
        scale += a+2+r
        sign_power += a+1+(r % 3)
        order, coeff = scalar_pair(a, r)
        expected_order += order
        lead *= coeff
    matrix = product(*matrices[::-1])
    trace = add(*(matrix[i][i] for i in range(3)))
    assert expected_order < scale
    assert min(trace) == expected_order-scale
    assert trace[min(trace)]*(-1)**sign_power == lead


if __name__ == '__main__':
    check_scalars()
    check_unit_errors()
    for factors in (((-1, 0),), ((-1, 1),), ((-1, 1), (-1, 4), (-1, 1)),
                    ((-1, 1), (-1, 0), (-1, 0), (-1, 1)),
                    ((-1, 1), (2, 2), (-1, 0), (1, 5)),
                    ((0, 2), (-1, 1), (-1, 1), (3, 8))):
        check_product(factors)
    print('Checked arbitrary positive magnitudes, unit errors, and trace poles.')
