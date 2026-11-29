"""Exact row tests for the proper-inclusion and residue-one criteria."""

from math import inf
from pathlib import Path
from runpy import run_path

mixed = run_path(str(Path(__file__).with_name('exterior-mixed-square-runs.py')))
mat, monomial, product, coefficient = (
    mixed[name] for name in ('mat', 'monomial', 'product', 'coefficient'))
B, A_J, F = (mixed[name] for name in ('B', 'A_J', 'F'))
g = mixed['base']['g']

# Primal coordinates (x, z/t, (y-z)/t²), dual to the weighted exterior frame.
basis = mat((1, 0, 0), (0, monomial(1), monomial(2)), (0, monomial(1), 0))
inverse = mat((1, 0, 0), (0, 0, monomial(-1)), (0, monomial(-2), monomial(-2, -1)))
H, T, T_inv = (product(inverse, g[name], basis) for name in ('h', 'turn', 'turn_inv'))
J, M = product(H, T_inv), product(H, H, T_inv)
K, Q = product(H, T), product(H, H, T)


def valuation(entry):
    return min(entry, default=inf)


def preserves_region(primal):
    first = valuation(primal[0][0])
    return (
        first < min(map(valuation, primal[0][1:]))
        and first == min(valuation(entry) for row in primal for entry in row)
    )


def check_core_witness():
    outside = mat((monomial(1),), (0,), (1,))
    for primitive in (B, A_J, F):
        assert abs(primitive[0][0][0]) == 1
        assert primitive[2][0].get(0, 0) == 0
        assert all(row[1].get(0, 0) == 0 for row in primitive)
        assert all(valuation(row[2]) >= 2 for row in primitive)
    for core in (B, A_J, F, product(B, A_J, F, B)):
        image = product(core, outside)
        assert valuation(image[0][0]) == 1
        assert valuation(image[2][0]) >= 2


def check_underpadding_and_left_unit():
    for r, m in ((1, 1), (3, 2)):
        core = product(*([J]*(2*r)), *([M]*(3*m)))
        assert preserves_region(product(core, K))
        collision = product(M, core, K)
        assert not preserves_region(collision)
        assert preserves_region(product(K, collision))


def residue_one_core(m, n, h, ending):
    return product(*([M]*ending), J, *([M]*(3*m+1)), J,
                   *([M]*(3*n+2)), *([H]*h), Q)


def check_residue_one():
    regular = ((0, 0, 0, 1), (1, 2, 0, 2), (0, 0, 1, 0), (0, 0, 1, 1),
               (0, 0, 3, 2), (1, 0, 4, 1), (0, 1, 2, 4))
    for case in regular:
        assert preserves_region(residue_one_core(*case))
    for case in ((0, 0, 0, 0), (0, 0, 0, 6), (0, 0, 2, 1), (0, 0, 4, 4)):
        assert preserves_region(product(Q, residue_one_core(*case)))
        assert preserves_region(product(K, residue_one_core(*case)))
    for case in ((1, 0, 0, 3), (3, 0, 0, 3), (0, 1, 1, 3), (0, 1, 4, 3)):
        assert preserves_region(product(Q, residue_one_core(*case)))
    exceptional_core = residue_one_core(0, 0, 0, 3)
    exceptional = product(Q, exceptional_core)
    assert tuple(map(valuation, exceptional[0])) == (-8, -7, -8)
    assert not preserves_region(exceptional)
    assert min(valuation(entry) for row in exceptional for entry in row) == -8
    assert coefficient(exceptional, -8) == ((6, 0, 1), (-1, 0, 0), (0, 0, 0))
    assert preserves_region(product(H, exceptional_core))
    for positive in (H, Q, K):
        assert preserves_region(product(exceptional, positive))

    # The small double-delay exception only uses these four fixed minors.
    core = product(B, A_J, B, A_J, B, B)
    minor = mixed['column_residual']
    assert valuation(minor(core, 1, 1)) == 18
    assert valuation(minor(core, 1, 2)) == 14
    assert minor(core, 1, 2)[14] == 1
    assert valuation(minor(core, 2, 1)) == 16
    assert minor(core, 2, 1)[16] == -1
    assert valuation(minor(core, 2, 2)) == 16
    assert coefficient(core, 0)[0][0] == 1


if __name__ == '__main__':
    check_core_witness()
    check_underpadding_and_left_unit()
    check_residue_one()
    print('Checked the region witness, proper inclusion below the old budget, and residue-one repairs.')
