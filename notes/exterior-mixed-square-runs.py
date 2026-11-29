"""Short exact checks of the residual jets and mixed recovery."""

from pathlib import Path
from runpy import run_path

square = run_path(str(Path(__file__).with_name('exterior-square-runs.py')))
base = square['base']
mat, monomial, product, coefficient = (
    square[name] for name in ('mat', 'monomial', 'product', 'coefficient'))
add, multiply = square['add'], square['multiply']
B, P = square['B'], square['P']
change, inverse_change = square['change'], square['inverse_change']
column_residual, pair_loss = square['column_residual'], square['pair_loss']
A_J = product(change, base['normalized'](1, base['j']), inverse_change)
F = product(change, square['F'], inverse_change)
E = mat((1, {0: 1, 2: 1}), (-1, {1: 1}))
L = mat(({1: 1}, {1: 1, 2: -1}), (1, {1: -1}))


def paired_jet(m):
    sign = (-1)**m
    return mat(({0: sign, 1: sign*m}, 0),
               ({0: -sign*m, 1: sign*(m-3*m*m)//2}, {0: sign, 1: 2*sign*m}))


def weighted_jet(m, alpha):
    sign = (-1)**m
    return mat(({0: sign*m, 1: sign*(alpha*m+(3*m*m-m)//2)}, {0: -sign, 1: -sign*(2*m+1)}),
               ({0: sign, 1: sign*(alpha+2*m+1)}, {1: -sign}))


def check_coefficients():
    assert A_J == mat((-1, {3: -1}, {3: -1, 4: 1}),
                      (0, {2: 1}, {2: 1, 3: -1}),
                      (0, {1: 1}, {2: -1}))
    assert F == mat(({0: -1, 1: 1}, {1: -1}, {4: 1}),
                    (-1, 0, {3: -1}), (0, 0, {2: -1}))
    E3 = product(E, E, E)
    assert coefficient(E3, 0) == ((-1, 0), (0, -1))
    assert coefficient(E3, 1) == ((-1, 1), (-1, -2))
    assert coefficient(E3, 2) == ((-2, 0), (0, -1))
    for m in (0, 1, 2, 5):
        left = product(L, *([E3]*m), L)
        right = paired_jet(m)
        assert coefficient(left, 0) == ((0, 0), (0, 0))
        for d in range(2):
            assert coefficient(left, d+1) == coefficient(right, d)
        finish = mat(({0: 1, 2: -1}, {2: -1}), (0, {1: -1}))
        for alpha in (0, 1):
            start = mat(({0: 1, 1: alpha, 2: 7}, {2: -1}), (0, {1: -1}))
            left = product(finish, *([E3]*m), E, E, start)
            right = weighted_jet(m, alpha)
            assert coefficient(left, 0) == ((0, 0), (0, 0))
            for d in range(2):
                assert coefficient(left, d+1) == coefficient(right, d)


def check_word(blocks):
    scaled, jets, N = [], [], 0
    for i, (kind, m) in enumerate(blocks):
        if kind == 'square':
            scaled.append(B)
            jets.append(E)
            N += 1
        elif kind == 'unit pair':
            scaled.append(product(A_J, *([B]*(3*m)), A_J))
            jets.append(paired_jet(m))
            N += 3*m+1
        elif kind == 'weighted pair':
            alpha = int(i+1 == len(blocks) or blocks[i+1][0] == 'unit pair')
            scaled.append(product(F, *([B]*(3*m+2)), F))
            jets.append(weighted_jet(m, alpha))
            N += 3*m+3
        else:
            raise ValueError(kind)
    matrix = product(*scaled)
    pivot = matrix[0][0]
    assert pivot[0] == 1
    residue = mat(*(tuple(column_residual(matrix, i, j) for j in (1, 2)) for i in (1, 2)))
    jet = product(*jets)
    scaled_jet = tuple(tuple(multiply(pivot, entry) for entry in row) for row in jet)
    assert all(d >= 3*N for row in residue for entry in row for d in entry)
    for d in range(2):
        assert coefficient(residue, 3*N+d) == coefficient(scaled_jet, d)

    collision = coefficient(jet, 0)[0][0] == 0
    for d in (0, 1):
        # Cancel the pivot through degree 3N+1 with inputs Y=1 and W=d*t.
        W = monomial(1, d)
        tail = add(matrix[0][1], multiply(W, matrix[0][2]))
        X = {}
        for n in range(3*N+2):
            X[n] = -tail.get(n, 0)-sum(c*X.get(n-k, 0) for k, c in pivot.items() if k)
        v = mat(({n: c for n, c in X.items() if c},), (1,), (W,))
        output = product(inverse_change, matrix, v)
        if collision:
            recovered = product(P, output)
            assert pair_loss(recovered) == 3*N+1
            assert all(n >= 3*N+1 for n in recovered[2][0])
        else:
            assert pair_loss(output) == 3*N
            assert all(n >= 3*N-1 for n in output[2][0])
    seed = mat((1,), (0,), (0,))
    for r in (1, 2, 4):
        output = product(matrix, change, *([P]*r), seed)
        assert min(output[0][0]) <= 2
    return collision


if __name__ == '__main__':
    check_coefficients()
    M = ('square', 0)
    assert check_word((M, ('unit pair', 1)))
    assert check_word((('unit pair', 2), M, M))
    assert not check_word((M, ('unit pair', 2), M, ('unit pair', 0)))
    assert check_word((('weighted pair', 0),))
    assert not check_word((('weighted pair', 0), M))
    assert not check_word((('weighted pair', 1), ('unit pair', 1)))
    print('Checked the three residual jets and mixed recovery with all final operator types.')
