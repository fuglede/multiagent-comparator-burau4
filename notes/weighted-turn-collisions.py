"""Check the weighted turn coefficients and the collision bounds' boundary cases."""

from pathlib import Path
from runpy import run_path

ops = run_path(str(Path(__file__).with_name('free-group-ping-pong.py')))
add, mat, monomial, product, shift = (ops[key] for key in ('add', 'mat', 'monomial', 'product', 'shift'))
H, M, T = (ops[key] for key in ('h', 'square_negative', 'turn'))
Q = product(H, H, T)
weighted = mat((1, 0, 0), (0, monomial(2), monomial(3)), (0, monomial(2), 0))
inverse = mat((1, 0, 0), (0, 0, monomial(-2)), (0, monomial(-3), monomial(-3, -1)))


def normalize(scale, *factors):
    polynomial = shift(product(inverse, *factors, weighted), scale)
    assert all(n >= 0 for row in polynomial for entry in row for n in entry)
    return polynomial


def difference(left, right):
    return tuple(add(a, {n: -c for n, c in b.items()}) for a, b in zip(left, right))


def coefficient(matrix, degree):
    return tuple(tuple(entry.get(degree, 0) for entry in row) for row in matrix)


def check():
    assert product(inverse, weighted) == product(weighted, inverse) == ops['identity']
    W, R, N = normalize(3, M, M, M), normalize(3, H, H, M, M), normalize(3, H, H, M)
    Y, V, S, P = normalize(1, H), normalize(3, Q, M), normalize(3, Q, M, M), normalize(2, Q)
    assert coefficient(W, 0) == ((1, 0, 0), (1, 1, 0), (1, 1, 0))
    assert coefficient(R, 0) == ((0, 1, 0), (-1, 0, 0), (-1, 0, 0))
    assert tuple(row[2] for row in coefficient(W, 1)) == (0, 0, 0)
    assert tuple(row[2] for row in coefficient(R, 1)) == (0, 0, 0)
    assert Y == mat((-1, monomial(3), monomial(4)), (0, {1: 1, 2: -1}, monomial(2)),
                    (0, monomial(1), 0))
    assert coefficient(N, 0) == ((-1, 0, 0), (0, 0, 0), (0, 0, 0))
    assert coefficient(N, 1) == ((1, -1, 0), (1, 0, 0), (1, 0, 0))
    assert coefficient(N, 2)[0] == (-1, 1, 0)
    assert coefficient(N, 2)[1:] == ((-1, 0, 0), (-1, 0, 0))
    assert coefficient(N, 3)[1] == (1, -1, 0)
    assert coefficient(S, 0) == ((-1, -1, 0),)*3
    assert coefficient(S, 1) == ((2, 1, 0), (3, 1, 0), (2, 1, 0))
    assert all(row[2] == 0 for row in coefficient(S, 2))
    assert coefficient((difference(S[2], S[0]),), 2) == ((2, 1, 0),)
    assert coefficient(V, 0) == ((1, 0, 0),)*3
    assert coefficient(V, 1) == ((-1, 1, 0),)*3
    delta = (difference(V[1], V[0]), difference(V[2], V[1]))
    assert coefficient(delta, 2) == ((-1, 0, 0), (0, 0, 0))
    assert coefficient(delta, 3) == ((-1, 0, 0), (0, -1, 0))
    assert coefficient(delta, 4)[0][2] == 0
    assert coefficient(P, 0)[0] == (-1, 0, 0)
    assert coefficient(P, 1)[0] == (1, 0, 0)
    assert coefficient(P, 2)[0] == (-1, 1, 0)
    assert difference(P[1], P[0]) == ({}, monomial(4, -1), monomial(3, -1))
    assert difference(P[2], P[1]) == (monomial(2), monomial(3), {})

    for matrix, column, level in (
        (S, mat((1,), (-1,), (0,)), 1),
        (V, mat(({1: -1, 2: 1},), (1,), (0,)), 3),
        (N, mat((monomial(1, -1),), (1,), (0,)), 2),
        (P, mat((monomial(2),), (1,), (1,)), 3),
    ):
        out = product(matrix, column)
        assert ops['column_min'](out, 0) == level
        assert any(row[0] for row in coefficient(out, level)[:2])

    start = mat(({0: 1, 1: 1, 2: -1, 3: -1, 4: -1},), (-1,), (0,))
    after = shift(product(P, S, start), -4)
    assert coefficient(after, 0) == ((0,), (0,), (1,))
    assert coefficient(after, 1)[:2] == ((0,), (-2,))
    for matrix, bound in ((W, 1), (R, 1), (Y, 2), (S, 2), (N, 3), (V, 4), (P, 3)):
        recovered = product(matrix, after)
        level = ops['column_min'](recovered, 0)
        assert level <= bound and any(row[0] for row in coefficient(recovered, level)[:2])

    column = mat((1,), (1,), (0,))
    operations = {'W': W, 'R': R, 'S': S, 'P': P, 'V': V, 'N': N, 'Y': Y}
    scales = {'W': 3, 'R': 3, 'S': 3, 'P': 2, 'V': 3, 'N': 3, 'Y': 1}
    total = 0
    for name in 'WWWRWRSRWRPVNYPS':
        out = product(operations[name], column)
        level = ops['column_min'](out, 0)
        assert any(row[0] for row in coefficient(out, level)[:2])
        total += scales[name] - level
        column = shift(out, -level)
    assert total > 0
    print('Checked the weighted coefficients, four sharp losses, seven recoveries, and a mixed turn product.')


if __name__ == '__main__':
    check()
