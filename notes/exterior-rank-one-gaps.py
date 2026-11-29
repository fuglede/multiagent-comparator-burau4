"""Check the two-jet transfer for interior rank-one residual blocks."""

from pathlib import Path
from runpy import run_path

mixed = run_path(str(Path(__file__).with_name('exterior-mixed-square-runs.py')))
mat, product, coefficient = (mixed[name] for name in ('mat', 'product', 'coefficient'))
B, A_J, P, F = (mixed[name] for name in ('B', 'A_J', 'P', 'F'))
inverse_change = mixed['inverse_change']
pair_loss = mixed['pair_loss']


def residual_jet(matrix, degree, first, second):
    # Subtraction after multiplying by the pivot tests the same area
    # because this scalar has constant coefficient plus or minus one.
    seed = mat((0,), (first,), (second,))
    image = product(matrix, seed)
    columns = tuple((pivot[0], row[0]) for pivot, row in zip(matrix, image))
    assert matrix[0][0][0] in (-1, 1)
    residual = tuple((mixed['column_residual'](columns, row, 1),) for row in (1, 2))
    assert all(n >= degree for row in residual for n in row[0])
    (y0,), (w0,) = coefficient(residual, degree)
    (y1,), (w1,) = coefficient(residual, degree+1)
    return (y0, w0), 2*(y0*w1-w0*y1)+w0*w0


def check_areas():
    for m in (0, 1, 3):
        for r in range(3):
            p = 3*m+r
            unit = product(*([B]*p), A_J)
            weight = product(*([B]*p), F)
            for y, w in ((1, 0), (2, -3), (-1, 2)):
                first, second = {0: y, 1: 2}, {0: w, 1: -1}
                _, area = residual_jet(unit, 3*p+1, first, second)
                assert area == (2*m+r-1)*y*y-2*y*w
                _, area = residual_jet(weight, 3*p+1, first, second)
                assert area == (2*m+int(r != 0))*y*y-2*y*w

        first, second = {0: 2, 1: 2}, {0: -3, 1: -1}
        p = 3*m+2
        pair_two = product(A_J, *([B]*p), A_J)
        constant, area = residual_jet(pair_two, 3*p+2, first, second)
        assert area == 4
        assert constant == (0, (-1)**m*2)

        p = 3*m+1
        pair_one = product(A_J, *([B]*p), A_J)
        constant, area = residual_jet(pair_one, 3*p+2, first, second)
        assert constant == (0, (-1)**m*2) and area == -4
        constant, area = residual_jet(product(B, pair_one), 3*p+5, first, second)
        assert constant == ((-1)**m*2, 0) and area == 0


def check_vertical_recovery():
    for p in (2, 5, 8):
        matrix = product(B, B, B, B, A_J, *([B]*p), A_J)
        (y, w), area = residual_jet(matrix, 3*p+14, {0: 2, 1: 2}, {0: 3, 1: -1})
        assert abs(y) == 2 and w == 0 and area == 16
        for w0, y1 in ((2, 1), (-3, 0), (1, -1)):
            (y, w), area = residual_jet(matrix, 3*p+15, {1: y1}, {0: w0, 1: -1})
            assert abs(y) == abs(y1-w0) and w == 0
            assert area == w0*w0-2*w0*y1+(2*y1-w0)**2


def check_vertical_obstruction():
    matrix = product(B, A_J, B, A_J)
    assert residual_jet(matrix, 10, 0, 1) == ((-1, 1), 3)
    assert residual_jet(matrix, 10, {2: 1}, 1) == ((0, 1), -1)


def force_pair_loss(core, loss, *, recover_with_square=False):
    for d in (0, 1):
        vector = mixed['cancel_pivot'](core, loss, d)
        image = product(inverse_change, core, vector)
        if recover_with_square:
            image = product(P, image)
        assert pair_loss(image) == loss
        assert all(n >= loss-1 for n in image[2][0])


def check_cancellation():
    pair_two = product(A_J, B, B, A_J)
    pair_one_recovered = product(B, A_J, B, A_J)
    force_pair_loss(product(B, A_J), 4)
    force_pair_loss(product(B, B, B, A_J), 11, recover_with_square=True)
    force_pair_loss(product(B, B, F), 8, recover_with_square=True)
    force_pair_loss(pair_two, 9, recover_with_square=True)
    force_pair_loss(pair_one_recovered, 8)
    force_pair_loss(product(pair_one_recovered, B, pair_two), 19)
    force_pair_loss(product(B, pair_two), 11)
    force_pair_loss(product(B, pair_two, B, B), 18)
    recovery = product(B, B, B, B, pair_two)
    force_pair_loss(recovery, 20)
    force_pair_loss(product(recovery, B, B), 27)


if __name__ == '__main__':
    check_areas()
    check_vertical_recovery()
    check_vertical_obstruction()
    check_cancellation()
    print('Checked the rank-one residual areas and recovery of the first pair.')
