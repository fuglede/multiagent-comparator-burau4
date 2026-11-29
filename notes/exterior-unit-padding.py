"""Short exact checks of where a positive unit can enter the mixed-run proof."""

from pathlib import Path
from runpy import run_path

mixed = run_path(str(Path(__file__).with_name('exterior-mixed-square-runs.py')))
base = mixed['base']
mat, product, coefficient = (mixed[name] for name in ('mat', 'product', 'coefficient'))
B, A_J, P, F = (mixed[name] for name in ('B', 'A_J', 'P', 'F'))
change, inverse_change = mixed['change'], mixed['inverse_change']
cancel_pivot = mixed['cancel_pivot']
K = base['base']['k']
C = product(change, base['normalized'](2, K), inverse_change)
P_weighted = product(change, P, inverse_change)


def normalize(matrix, vector):
    output = product(matrix, vector)
    return base['shift'](output, -mixed['pair_loss'](output))


def check_positive_states():
    assert C == mat(({2: 1, 3: -1}, {2: -1, 3: 1}, {3: 1}),
                    ({1: -1, 2: 1}, {2: -1}, 0), ({1: 1}, 0, 0))
    e1, e2 = mat((1,), (0,), (0,)), mat((0,), (1,), (0,))
    after_unit = normalize(C, e1)
    assert coefficient(after_unit, 0) == ((0,), (-1,), (1,))
    assert coefficient(normalize(C, e2), 0)[0] == (-1,)
    after_weight = normalize(F, after_unit)
    assert coefficient(after_weight, 0) == ((0,), (-1,), (0,))
    assert coefficient(after_weight, 1)[2] == (-1,)
    assert coefficient(product(P_weighted, after_unit), 0)[2] == (0,)
    assert all(mixed['pair_loss'](product(C, C, vector)) == 3 for vector in (e1, e2))


def force_pair_loss(core, loss, *, recover_with_square=False):
    # The first row before K has a t times a unit pivot on Y. Change the
    # incoming Y so the first output vanishes through the sharp loss degree.
    matrix = product(core, base['shift'](C, -1))
    x, y, w = matrix[0]
    row = base['shift'](((y, x, w),), -1)
    for d in (0, 1):
        swapped = cancel_pivot(row, loss-1, d)
        source = (swapped[1], swapped[0], swapped[2])
        assert coefficient(source, 0)[0] == (1,)
        image = product(matrix, source)
        if recover_with_square:
            image = product(P_weighted, image)
        image = product(inverse_change, image)
        assert mixed['pair_loss'](image) == loss
        assert all(n >= loss-1 for n in image[2][0])


def check_recovery():
    force_pair_loss(product(B, B), 6)
    force_pair_loss(B, 4, recover_with_square=True)
    first_weight = product(F, B, B, F)
    next_weight = product(F, *([B]*5), F)
    force_pair_loss(product(next_weight, first_weight), 28, recover_with_square=True)
    force_pair_loss(product(A_J, B), 5)
    force_pair_loss(product(B, B, B, A_J, B), 14)
    force_pair_loss(product(B, A_J), 4)
    force_pair_loss(A_J, 2, recover_with_square=True)
    force_pair_loss(product(A_J, B, B, B), 11, recover_with_square=True)


def check_seed():
    seed = mat((1,), (0,), (0,))
    v = seed
    for r in range(10):
        after_unit = normalize(C, v)
        assert min(after_unit[0][0]) <= 2
        assert min(product(F, after_unit)[0][0]) <= 2
        v = product(P_weighted, v)


def check_pooled_padding():
    seed = mat((1,), (0,), (0,))
    image = product(B, B, C, B, P_weighted, P_weighted, seed)
    assert mixed['pair_loss'](image) < 10


if __name__ == '__main__':
    check_positive_states()
    check_recovery()
    check_seed()
    check_pooled_padding()
    print('Checked the positive unit state, both residual entry and exit rules, and the seed.')
