"""Exact checks of the leading-plane transition matrices."""

from pathlib import Path
from runpy import run_path

core = run_path(str(Path(__file__).with_name('exterior-cone-inclusion.py')))
H, Q, K, J, M = (core[name] for name in ('H', 'Q', 'K', 'J', 'M'))
B, A_J, F = (core[name] for name in ('B', 'A_J', 'F'))
product, coefficient, valuation = (core[name] for name in ('product', 'coefficient', 'valuation'))
E = product(Q, core['residue_one_core'](0, 0, 0, 3))


def leading(matrix):
    order = min(valuation(entry) for row in matrix for entry in row)
    return order, coefficient(matrix, order)


def check_balanced_lead(word, weight, direction, residual):
    (a, b), (c, d) = residual
    order, lead = leading(word)
    expected = ((a, b, 0), (c, d, 0), (direction*c, direction*d, 0))
    negative = tuple(tuple(-entry for entry in row) for row in expected)
    assert order == -weight
    assert lead in (expected, negative)


def check_balanced_actions():
    check_balanced_lead(M, 1, 1, ((1, 1), (-1, 0)))
    paired_unit = product(J, *([M]*6), J)
    check_balanced_lead(paired_unit, 7, 0, ((1, 0), (-2, 1)))
    paired_weight = product(H, *([M]*5), H)
    check_balanced_lead(paired_weight, 6, 1, ((1, -1), (1, 0)))
    check_balanced_lead(product(M, paired_unit), 8, 1, ((-1, 1), (-1, 0)))


def check_core_from_minors(primal, scaled, scale, direction, determinant):
    minor = core['mixed']['column_residual']
    residual = tuple(tuple(minor(scaled, i, j) for j in (1, 2)) for i in (1, 2))
    order, ((a, b), (c, d)) = leading(residual)
    expected = ((a, b, 0), (c, d, 0), (direction*c, direction*d, 0))
    expected = tuple(tuple(determinant*entry for entry in row) for row in expected)
    assert 2*order <= 3*scale
    assert leading(primal) == (order-2*scale, expected)


def check_arbitrary_negative_cores():
    check_core_from_minors(H, F, 1, 1, 1)
    check_core_from_minors(J, A_J, 1, 0, -1)
    check_core_from_minors(product(J, M, J), product(A_J, B, A_J), 4, 0, -1)
    check_core_from_minors(product(H, J, M, M, J, H),
                           product(F, A_J, B, B, A_J, F), 8, 1, 1)


def least_product_coefficient(*factors):
    return coefficient(product(*factors), sum(leading(factor)[0] for factor in factors))


def check_exception_actions():
    assert leading(E) == (-8, ((6, 0, 1), (-1, 0, 0), (0, 0, 0)))
    second_outside = product(M, M)
    assert core['preserves_region'](E) is False
    assert any(any(row) for row in least_product_coefficient(E, second_outside))
    assert any(any(row) for row in least_product_coefficient(E, second_outside, E, M))

    shear = product(M, M, M, J, *([M]*18), J)
    check_balanced_lead(shear, 22, 1, ((1, 0), (-6, 1)))
    assert any(any(row) for row in least_product_coefficient(E, shear, H))
    assert not any(any(row) for row in least_product_coefficient(H, E, shear, H, E, shear))


def check_one_negative_turn():
    heavy = product(H, H, M)
    assert leading(heavy) == (-3, ((-1, -1, 0), (0, 0, 0), (0, 0, 0)))
    assert not any(any(row) for row in least_product_coefficient(heavy, K))
    assert any(any(row) for row in least_product_coefficient(K, heavy))


if __name__ == '__main__':
    check_balanced_actions()
    check_arbitrary_negative_cores()
    check_exception_actions()
    check_one_negative_turn()
    print('Checked the balanced leading planes, the exceptional transition, and the scalar obstruction.')
