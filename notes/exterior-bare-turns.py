"""Replay the two larger bare turns in the weighted exterior frame."""

from pathlib import Path
from random import Random
from runpy import run_path

base = run_path(str(Path(__file__).with_name('exterior-turns.py')))
mat, monomial, product, shift, coefficient = (
    base[name] for name in ('mat', 'monomial', 'product', 'shift', 'coefficient'))
P, F = base['p'], base['y']
g = base['g']
h, q, m, j = (base[name] for name in ('h', 'q', 'm', 'j'))
normalized = base['normalized']
names = ('W', 'V', 'S', 'PW', 'N1', 'N2', 'N3', 'J1', 'J2')
blocks = {name: (scale, normalized(scale, *word))
          for name, (scale, word, _, _) in zip(names, base['resets'])}


def add_rows(first, second, exponent=0, sign=1):
    return tuple(g['add'](a, {i + exponent: sign * value for i, value in b.items()})
                 for a, b in zip(first, second))


def check_rows():
    assert add_rows(F[0], F[1], 1) == ({0: -1}, {1: -1}, {})
    assert add_rows(P[0], P[1], 1) == ({}, {0: 1}, {2: -1})
    PP = product(P, P)
    assert add_rows(PP[0], PP[1], 1) == ({0: -1, 1: 1}, {0: 1, 1: -1}, {2: -1})
    assert add_rows(F[0], F[1], sign=-1) == ({1: 1}, {1: -1}, {4: 1, 5: 1})

    for name, (_, A) in blocks.items():
        first, second, third = A
        D = add_rows(first, second, sign=-1)
        dec = add_rows(second, third, 2, -1)
        a = first[0][0]
        b = first[0].get(1, 0)
        e = third[0].get(0, 0)
        if name == 'W':
            assert D[0].get(1, 0) == -a
            assert e == 0 and b + e + D[0].get(2, 0) == -a
            assert not any(k <= 4 for k in D[1])
        elif name.startswith('N'):
            assert e == 0 and D[0].get(1, 0) == 0 and D[0].get(2, 0) == a
            assert not any(k < 4 for k in D[1])
            assert D[1].get(4, 0) == (-1 if name == 'N1' else 0)
            assert b - D[0].get(3, 0) == -a
            assert all(k >= 4 for row in third[1:] for k in row)
            assert all(k >= 4 for k in third[0])
            assert not any(k <= 5 for k in D[1] if name != 'N1')
            assert not any(k <= 5 for k in D[2] if name != 'N1')
            assert not any(k < 5 for k in D[2] if name == 'N1')
        elif name in ('V', 'S', 'PW'):
            assert second[0].get(1, 0) == a
            assert b + e - second[0].get(2, 0) == a
            assert not any(k < 3 for k in second[1])
            if name == 'V':
                assert second[1].get(3, 0) == 1
            else:
                assert not any(k <= 4 for k in second[1])
        else:
            if name == 'J1':
                assert not dec[0]
                assert dec[1].get(5, 0) == -1 and not any(k < 5 for k in dec[1])
                assert not any(k < 7 for k in dec[2])
            else:
                assert not any(k <= 4 for k in dec[0])
                assert not any(k <= 5 for row in dec[1:] for k in row)


def critical_coefficients():
    # Each formula is linear in the independent input coefficients.
    for kind, d, n in (('U', 0, 5), ('U', 1, 2), ('V', 0, 4), ('V', 1, 1)):
        A = product(P, P, F, F, *([P] * n))
        for step in range(10):
            a, b, x2, y2, e, x3, y3, z1, z2, z3 = (int(i == step) for i in range(10))
            y0, y1 = (a, b+d*a) if kind == 'U' else (0, d*a)
            v = mat(({0: a, 1: b, 2: x2, 3: x3},), ({0: y0, 1: y1, 2: y2, 3: y3},),
                    ({0: e, 1: z1, 2: z2, 3: z3},))
            image = product(A, v)
            assert coefficient(image, 0) == ((0,),)*3
            sign = 1 if d == 0 else -1
            assert coefficient(image, 1)[:2] == ((0,), (sign*a,))
            assert coefficient(image, 2)[0] == (0,)
            value = (3*a + e + (x2 if kind == 'U' else 0) - y2 if d == 0 else
                     -(3*a + b + e + x2 - y2) if kind == 'U' else -(a + b + e - y2))
            assert coefficient(image, 3)[0] == (value,)


def apply(A, v):
    image = product(A, v)
    loss = min(n for row in image[:2] for n in row[0])
    assert all(n >= loss for n in image[2][0])
    return shift(image, -loss), loss


def before_reset(v):
    a, c, _ = (row[0] for row in coefficient(v, 0))
    if a:
        return 0
    b = coefficient(v, 1)[0][0]
    if b:
        assert b*c < 0
        return 1
    x2 = coefficient(v, 2)[0][0]
    assert x2*c > 0
    return 2


def large_magnitude_coefficients():
    count = 0
    for _, block in tuple(blocks.values())[:7]:
        for loss, sign in ((0, 1), (1, -1), (2, 1)):
            source = mat(({loss: sign, loss + 1: 3, loss + 2: -2},), (1,), ({0: 2, 2: -1},))
            cleared, observed = apply(block, source)
            assert observed == loss
            a, c, _ = (row[0] for row in coefficient(cleared, 0))
            b, k, _ = (row[0] for row in coefficient(cleared, 1))
            for extra in range(6):
                dressed = product(*([F] * extra), cleared) if extra else cleared
                A, C, _ = (row[0] for row in coefficient(dressed, 0))
                B, K, _ = (row[0] for row in coefficient(dressed, 1))
                if A != C or B != K:
                    continue
                collision = product(P, P, dressed)
                _, second, _ = (row[0] for row in coefficient(collision, 0))
                L = add_rows(collision[0], collision[1], 1)[0]
                order = min(L)
                leading = (-1)**order*L[order]
                recovered = collision
                for _ in range(order+1):
                    recovered, _ = apply(F, recovered)
                recovered = product(P, P, recovered)
                level = before_reset(recovered)
                if leading != second:
                    assert level == 1
                    continue
                assert level == 2
                c_out = coefficient(recovered, 0)[1][0]
                x2_out = coefficient(recovered, 2)[0][0]
                D = add_rows(cleared[0], cleared[1], sign=-1)[0]
                if a == c and b == k:
                    expected = 2*a + b - D.get(3, 0)
                elif a == c:
                    expected = 2*a + b + D.get(2, 0)
                else:
                    expected = a + k
                assert a*x2_out == c_out*expected
                count += 1
    assert count > 50
    print(f'Checked {count} higher-weight two-loss coefficients.')


def run_controls():
    seed = mat((1,), (0,), (0,))
    W = blocks['W'][1]
    v, _ = apply(W, seed)
    for A in (P, P, F, F, P, P):
        v, _ = apply(A, v)
    assert before_reset(v) == 2
    v, loss = apply(blocks['V'][1], v)
    a = coefficient(v, 0)[0][0]
    k = coefficient(v, 1)[1][0]
    assert loss == 2 and (k - a)*a > 0

    rng = Random(9024)
    count = 0
    for choices, magnitude in ((tuple(blocks.values()), 3), (tuple(blocks.values())[:7], 12)):
        for _ in range(144):
            v = seed
            for _ in range(5):
                expected = before_reset(v)
                scale, reset = rng.choice(choices)
                v, loss = apply(reset, v)
                assert loss == expected and loss < scale
                for _ in range(rng.randrange(5)):
                    v, loss = apply(F, v)
                    assert loss == 0
                for _ in range(rng.randrange(1, 9)):
                    v, loss = apply(P, v)
                    assert loss == 0
                for _ in range(rng.randrange(magnitude)):
                    v, loss = apply(F, v)
                    assert loss <= 1
                for _ in range(rng.randrange(8)):
                    v, loss = apply(P, v)
                    assert loss == 0
                count += 1
            before_reset(v)
    print(f'Checked {count} exact clearing intervals and the forced two-loss example.')


if __name__ == '__main__':
    check_rows()
    critical_coefficients()
    large_magnitude_coefficients()
    run_controls()
