"""Check the exterior minor bounds and the padded turn products."""

from pathlib import Path
from random import Random
from runpy import run_path

base = run_path(str(Path(__file__).with_name('exterior-bare-turns.py')))
g, blocks = base['g'], base['blocks']
P, F = base['P'], base['F']
J = base['base']['negative_unit']
K = base['base']['positive_unit']
mat, monomial, product, shift = (base[n] for n in ('mat', 'monomial', 'product', 'shift'))
add, multiply = g['add'], g['mul']


def minors(A, pivot, row):
    return tuple(add(multiply(A[pivot][0], A[row][j]),
                     {n: -c for n, c in multiply(A[row][0], A[pivot][j]).items()})
                 for j in (1, 2))


def orders(row):
    return tuple(min(p) if p else None for p in row)


def check():
    rows = [
        ('V', 0, (3, 4), (3, 4), 3, 0, 0),
        ('N1', 0, (4, 5), (4, 6), 4, 0, 0),
        ('W', 0, (9, 11), (9, 9), 9, 1, 1),
        ('PW', 0, (9, 11), (9, 11), 9, 1, 1),
        ('N3', 0, (10, 12), (11, 11), 10, 1, 0),
        ('S', 0, (7, 7), (7, 7), 7, 0, 0),
        ('N2', 0, (10, 8), (7, 8), 8, 0, 1),
        ('J2', 0, (8, 10), (7, 7), 8, 0, 1),
        ('PPJ1', 0, (5, 7), (5, 7), 5, 1, 0),
        ('PJ', 1, (None, 3), (3, 3), 3, 0, 0),
        ('PJJ', 1, (3, 5), (3, 5), 3, 1, 0),
    ]
    matrices = {name: value for name, (_, value) in blocks.items()}
    matrices.update(PPJ1=product(P, P, matrices['J1']), PJ=product(P, J), PJJ=product(P, J, J))
    for name, pivot, pair, third, degree, allowed_pole, output_pole in rows:
        A = matrices[name]
        assert A[pivot][0].get(0, 0) in (-1, 1)
        for row in A:
            assert min(row[1], default=10**6) > 0
            assert min(row[2], default=10**6) > allowed_pole
        E = minors(A, pivot, 1-pivot)
        D = minors(A, pivot, 2)
        assert orders(E) == pair and orders(D) == third
        if name == 'S':
            assert E[0][7] == E[1][7] == 1
        elif name not in ('N2', 'PJ'):
            assert pair[0] == degree < pair[1] - allowed_pole

        # Cancel the pivot row through degree r, to attain the loss bound.
        Z = monomial(-allowed_pole)
        right = add(A[pivot][1], multiply(A[pivot][2], Z))
        X = {}
        unit = A[pivot][0][0]
        for k in range(degree+1):
            X[k] = -unit * (right.get(k, 0) + sum(
                value*X.get(k-n, 0) for n, value in A[pivot][0].items() if n > 0))
        _, loss = normalize(A, mat((X,), (1,), (Z,)))
        assert loss == degree
        image = product(A, mat((X,), (1,), (Z,)))
        assert min(image[2][0], default=10**6) >= degree-output_pole

    pjk = shift(product(P, J, K), -2)
    assert base['coefficient'](pjk, 0) == ((0, 0, 0), (1, -1, 0), (1, -1, 0))
    assert orders(minors(pjk, 1, 0)) == orders(minors(pjk, 1, 2)) == (1, 3)

    j2 = product(J, J)
    assert j2[0][0] == {0: 1}
    assert j2[1:] == mat((0, monomial(3), 0), (0, 0, monomial(3)))
    for r in range(5):
        odd = product(P, *([J]*(2*r+1)))
        for row in (0, 2):
            assert minors(odd, 1, row) == tuple({i+3*r: c for i, c in m.items()}
                                               for m in minors(matrices['PJ'], 1, row))


def normalize(A, v):
    output = product(A, v)
    loss = min(n for row in output[:2] for n in row[0])
    assert all(n >= loss-1 for n in output[2][0])
    return shift(output, -loss), loss


def run_controls():
    W, V, S, PW, N1, N2, N3, J1, J2 = (data for _, data in blocks.values())
    recipes = [(1, (F,)), (1, (P,)), (2, (K,)), (4, (V, P)),
               (9, (P, N2, P, P, P)), (9, (P, J2, P, P, P)),
               (5, (P, P, J1)), (3, (P, J, P)), (3, (P, J, J)),
               (4, (P, J, K))]
    for h in range(4):
        powers = (F,)*h
        recipes += [(4+h, (N1, *powers, P)), (9+h, (W, *powers, P, P, P)),
                    (9+h, (PW, *powers, P, P)), (10+h, (N3, *powers, P, P, P)),
                    (7+h, (S, P, *powers, P))]
    for r in range(1, 5):
        recipes += [(3*r, (J,)*(2*r)+(P,)*r),
                    (3*r+3, (P,)+(J,)*(2*r+1)+(P,)*(r+1))]
    normalized = [(scale, product(*recipe)) for scale, recipe in recipes]
    seed = mat((1,), (0,), (0,))
    for scale, A in normalized:
        _, loss = normalize(A, seed)
        assert loss < scale
    rng = Random(351573)
    for _ in range(120):
        v = seed
        for _ in range(12):
            scale, A = rng.choice(normalized)
            v, loss = normalize(A, v)
            assert loss <= scale
    print('Checked the exterior minors and 1,440 mixed padded factors.')


if __name__ == '__main__':
    check()
    run_controls()
