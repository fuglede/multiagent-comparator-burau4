"""Check the moving-pivot coefficients for the exterior-square run proof."""

from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name('exterior-bare-turns.py')))
mat, monomial, product, coefficient = (
    base[name] for name in ('mat', 'monomial', 'product', 'coefficient'))
add, multiply = base['g']['add'], base['g']['mul']
M = base['normalized'](2, base['m'])
P, F = base['P'], base['F']
change = mat((1, 0, 0), (0, 1, 0), (0, 0, monomial(1)))
inverse_change = mat((1, 0, 0), (0, 1, 0), (0, 0, monomial(-1)))
B = product(change, M, inverse_change)


def column_residual(matrix, row, column):
    principal = multiply(matrix[0][0], matrix[row][column])
    removed = multiply(matrix[row][0], matrix[0][column])
    return add(principal, {degree: -value for degree, value in removed.items()})


def pair_loss(column):
    return min(n for row in column[:2] for n in row[0])


def check_projective_limit():
    h, m = base['h'], base['m']
    turn, inverse_turn = (base['base'][name] for name in ('t', 'ti'))
    seed = mat((1,), (0,), (0,))
    form = mat(({0: 1, 1: 1}, {1: -1}, 0))
    assert product(h, inverse_turn, seed) == mat((1,), (1,), (1,))
    assert product(turn, seed) == mat((-1,), (-1,), (-1,))
    assert product(form, h) == tuple(tuple(multiply(monomial(-1, -1), entry) for entry in row)
                                     for row in form)
    image = product(inverse_turn, m, seed)
    assert product(form, image) == mat((0,))
    assert image[1][0] == {1: 1, -1: -1}
    median = mat(({1: 1},), ({0: 1, 1: 1},), (1,))
    opposite = tuple(({degree: -value for degree, value in row[0].items()},) for row in median)
    assert product(h, median) == median
    assert product(turn, turn, median) == opposite
    assert product(form, inverse_turn, m, median) == mat(({-1: 1, 3: -1},))
    plane_form = mat((0, -1, {0: 1, 1: 1}))
    assert product(plane_form, inverse_turn, h, inverse_turn, median) == mat(({-1: -1, 3: 1},))


def check():
    assert B == mat(({0: 1, 1: -1}, {4: -1, 5: 1}, {4: -1, 5: 1, 6: -1}),
                    (1, {3: 1, 4: -1}, {3: 1, 4: -1, 5: 1}),
                    (0, {3: -1}, {4: 1}))
    A = mat(({0: 1}, {0: 1}), ({0: -1}, {1: 1}))
    assert coefficient(product(A, A, A), 0) == ((-1, 0), (0, -1))
    assert coefficient(product(A, A, A), 1) == ((-1, 1), (-1, -2))
    assert coefficient(product(A, A), 1) == ((0, 1), (-1, 0))

    for n in range(1, 9):
        power = product(*([B]*n))
        residual = mat(*(tuple(column_residual(power, i, j) for j in (1, 2)) for i in (1, 2)))
        assert all(k >= 3*n for row in residual for entry in row for k in entry)
        expected = product(*([A]*n))
        pivot = power[0][0]
        expected = tuple(tuple(multiply(pivot, entry) for entry in row) for row in expected)
        for k in range(2):
            assert coefficient(residual, 3*n+k) == coefficient(expected, k)

        # Cancel the pivot through the highest relevant degree.
        # The first pair starts with (0,1) and W=tZ has linear coefficient d.
        for d in (0, 1):
            W = monomial(1, d)
            tail = add(power[0][1], multiply(W, power[0][2]))
            X = {}
            for k in range(3*n+3):
                X[k] = -tail.get(k, 0) - sum(c*X.get(k-j, 0) for j, c in pivot.items() if j)
            v = mat(({k: c for k, c in X.items() if c},), (1,), (W,))
            image = product(inverse_change, power, v)
            if n % 3 == 2:
                after_q = product(P, image)
                assert pair_loss(after_q) == 3*n+1
                assert all(k >= 3*n+1 for k in after_q[2][0])
                if d:
                    after_h = product(F, image)
                    assert pair_loss(after_h) == 3*n+2
                    assert all(k >= 3*n+1 for k in after_h[2][0])
            else:
                assert pair_loss(image) == 3*n
                assert all(k >= 3*n-1 for k in image[2][0])

    seed = mat((1,), (0,), (0,))
    for n in range(1, 9):
        before = product(*([P]*n), seed)
        assert min(before[0][0]) <= 1
        assert pair_loss(product(*([M]*n), before)) <= 1
    check_projective_limit()
    print('Checked the moving-pivot identities, the three loss cases, and the projective limit.')


if __name__ == '__main__':
    check()
