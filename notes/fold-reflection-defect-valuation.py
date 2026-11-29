"""Replay the transfer projection, leading scalar, and weak-bound coefficients."""

from functools import reduce
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

local = run_path(str(Path(__file__).with_name("fold-reflection-leading-terms.py")))
add, mul, neg = (local[k] for k in ("add", "times", "neg"))
zero, one, r = {}, {0: 1}, {1: 1}
r2, denominator = {2: 1}, {0: 1, 1: -1, 2: 1}
identity = ((one, zero, zero), (zero, one, zero), (zero, zero, one))
X = ((neg(add(one, r)), neg(add(one, r)), neg(r)), (one, zero, zero), (zero, one, zero))
Y = ((neg(add(one, r)), neg(r), neg(add(r, r2))), (zero, zero, r), (one, zero, zero))


def multiply(left, right):
    return tuple(tuple(add(*(mul(a, b) for a, b in zip(row, column)))
                       for column in zip(*right)) for row in left)


def sum_matrices(*matrices):
    return tuple(tuple(add(*(matrix[i][j] for matrix in matrices))
                       for j in range(3)) for i in range(3))


def scale(p, matrix):
    return tuple(tuple(mul(p, e) for e in row) for row in matrix)


def trace(matrix):
    return add(*(matrix[i][i] for i in range(3)))


def coefficient(matrix, k):
    return tuple(tuple(p.get(k, 0) for p in row) for row in matrix)


def int_multiply(left, right):
    return tuple(tuple(sum(a*b for a, b in zip(row, column)) for column in zip(*right))
                 for row in left)


def int_trace(*factors):
    value = reduce(int_multiply, factors)
    return sum(value[i][i] for i in range(3))


Q = sum_matrices(multiply(X, X), X, identity)
P = sum_matrices(multiply(Y, Y), scale(r, Y), scale(r2, identity))
assert multiply(Q, Q) == scale(denominator, Q)
assert multiply(P, P) == scale(denominator, P)
assert multiply(X, Q) == scale(neg(r), Q)
assert multiply(Y, P) == scale(neg(one), P)

complement = sum_matrices(scale(denominator, identity), scale(neg(one), Q))
plateau = (complement, multiply(X, complement), multiply(multiply(X, X), complement))
assert multiply(X, plateau[2]) == complement
assert [trace(multiply(P, A)) for A in plateau] == [
    {0: 1, 1: -2, 2: 2, 3: -2, 4: 1},
    {0: -1, 1: 1, 2: -1, 3: 1},
    {1: 1, 2: -1, 3: 1, 4: -1},
]
assert trace(multiply(P, Q)) == r2

Y0 = coefficient(P, 0)
K = coefficient(sum_matrices(scale(denominator, Y), P), 1)
X0 = tuple(coefficient(A, 0) for A in plateau)
assert int_trace(Y0, X0[2], int_multiply(K, K), X0[2]) == 0
for e in (0, 1):
    assert int_trace(Y0, X0[e], K, X0[2]) == -e
    assert int_trace(Y0, X0[2], K, X0[e]) == -e
    assert int_trace(Y0, X0[2], K, X0[e], K, X0[2]) == e-1


def relative_coefficient(short, long):
    count = len(short)
    exponents = tuple(u % 3 for u in short)
    defects = tuple(e == 2 for e in exponents)
    adjacent = tuple(int(defects[i]) + defects[(i+1) % count] for i in range(count))
    assert all(v >= d for v, d in zip(long, adjacent))
    answer = 0
    for bits in product((False, True), repeat=count):
        if any(pick and v != d for pick, v, d in zip(bits, long, adjacent)):
            continue
        if any(defects[i] and bits[i-1] and bits[i] for i in range(count)):
            continue
        if not any(bits):
            answer += 1
            continue
        assert not all(bits)
        sign = 1
        for i in range(count):
            if not bits[i] or bits[i-1]:
                continue
            j = (i+1) % count
            if bits[j]:
                assert not bits[(j+1) % count]
                if exponents[j] != 0:
                    sign = 0
            elif long[i] != 1 or sorted((exponents[i], exponents[j])) != [1, 2]:
                sign = 0
            sign = -sign
        answer += sign
    parity = sum(long) + exponents.count(1)
    return sum(defects), answer * (-1)**(parity % 2)


def check(short, long):
    factors = (factor for u, v in zip(short, long) for factor in (X,) * u + (Y,) * v)
    polynomial = trace(reduce(multiply, factors, identity))
    degree, leading = relative_coefficient(short, long)
    assert min(polynomial, default=degree) >= degree
    assert polynomial.get(degree, 0) == leading
    if min(long) >= 2:
        assert leading in (-1, 1)
    return polynomial


fixture = ((2, 1), (1, 5))
assert relative_coefficient(*fixture)[1] == 0
assert check(*fixture) != {5: 1}
random = Random(6094)
checks = 1
for length in range(1, 9):
    for _ in range(36):
        short = tuple(random.randint(1, 7) for _ in range(length))
        bounds = tuple(int(short[i] % 3 == 2) + (short[(i+1) % length] % 3 == 2)
                       for i in range(length))
        long = tuple(random.randint(max(1, bound), 5) for bound in bounds)
        check(short, long)
        checks += 1
print(f"Checked the projection identities, local scalars, and {checks} exact transfer traces.")
