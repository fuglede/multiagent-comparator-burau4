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

# At the universal lower bound, a selected cluster can save at most one
# order. Compute the scalar of every cluster that can meet that bound.
assert int_multiply(int_multiply(K, X0[2]), int_multiply(K, X0[2])) == int_multiply(K, X0[2])
assert int_multiply(int_multiply(X0[2], K), int_multiply(X0[2], K)) == int_multiply(X0[2], K)
assert int_trace(Y0, X0[2], K, X0[2]) == 1
for before, after in product(range(2), repeat=2):
    factors = (X0[2],) + (K, X0[2])*before + (int_multiply(K, K), X0[2]) + (K, X0[2])*after
    assert int_trace(Y0, *factors) == 0
    if before or after:
        for e in range(2):
            factors = (X0[2], K)*before + (X0[e],) + (K, X0[2])*after
            assert int_trace(Y0, *factors) == (-1 if e == int(not (before and after)) else 0)


def universal_bound(short, long):
    count = len(short)
    assert count >= 2
    exponents = tuple(u % 3 for u in short)
    eligible = tuple(long[i] == 1 and exponents[i] == exponents[(i+1) % count] == 2
                     for i in range(count))
    choices = tuple(product((False, True), repeat=count))
    saved = max(sum(bits) for bits in choices
                if all(not bit or (eligible[i] and not bits[i-1])
                       for i, bit in enumerate(bits)))
    signed_count = 0
    for bits in choices:
        if all(bits):
            continue
        negative_clusters = 0
        contribution = 1
        for i, bit in enumerate(bits):
            if not bit or bits[i-1]:
                continue
            length = 1
            while bits[(i+length) % count]:
                length += 1
            v = tuple(long[(i+j) % count] for j in range(length))
            e = tuple(exponents[(i+j) % count] for j in range(length+1))
            cost = sum(v) - e.count(2)
            if cost > 0:
                contribution = 0
                break
            if cost == -1:
                negative_clusters += 1
                scalar = 1
            elif 2 in v:
                scalar = 0
            else:
                interior = next(j for j, value in enumerate(e) if value != 2)
                edge = interior in (0, length)
                scalar = -1 if e[interior] == int(edge) else 0
            contribution *= (-1)**((sum(v) + e.count(1)) % 2) * scalar
        if negative_clusters == saved:
            signed_count += contribution
    sign = (-1)**((sum(long) + exponents.count(1)) % 2)
    return exponents.count(2) - saved, sign * signed_count


for pair_count in range(2, 9):
    for _ in range(45):
        short = tuple(random.randint(1, 6) for _ in range(pair_count))
        long = tuple(random.randint(1, 4) for _ in range(pair_count))
        factors = (a for u, v in zip(short, long) for a in (X,) * u + (Y,) * v)
        polynomial = trace(reduce(multiply, factors, identity))
        degree, bound_coefficient = universal_bound(short, long)
        assert min(polynomial, default=degree) >= degree
        assert polynomial.get(degree, 0) == bound_coefficient
print("Checked the universal lower-bound coefficient on 315 additional products.")


column, row = (one, r, neg(one)), (one, r, r)
assert P == tuple(tuple(mul(a, b) for b in row) for a in column)


def projected_trace(short, long, cuts):
    """Return the numerator after taking the rank-one projectors at the cuts."""
    factors = (factor for i, (u, v) in enumerate(zip(short, long))
               for factor in (X,) * u + ((scale(neg(one) if v % 2 else one, P),)
                                         if i in cuts else (Y,) * v))
    return trace(reduce(multiply, factors, identity))


def transfer_product(short, long):
    factors = (factor for u, v in zip(short, long) for factor in (X,) * u + (Y,) * v)
    return reduce(multiply, factors, identity)


def check_cuts(short, long, cuts):
    value = transfer_product(short, long)
    original = trace(value)
    projected = projected_trace(short, long, cuts)
    assert sum(c * (-1)**n for n, c in projected.items()) % 2 == 1
    shifted = mul(original, reduce(mul, (denominator for _ in cuts), one))
    difference = add(shifted, neg(projected))
    beta, coefficient = universal_bound(short, long)
    alpha = min(max(1, long[i] - 2) for i in cuts)
    assert min(difference, default=beta + alpha) >= beta + alpha
    return value, beta, coefficient, projected


value, beta, coefficient, projected = check_cuts(*fixture, {1})
assert (beta, coefficient, min(projected), min(trace(value))) == (1, 0, 2, 2)
for _ in range(175):
    size = random.randint(2, 8)
    short = tuple(random.randint(1, 6) for _ in range(size))
    long = (random.randint(2, 8),) + tuple(random.randint(1, 6) for _ in range(size - 1))
    cuts = {0} | {i for i in range(1, size) if long[i] >= 2 and random.choice((True, False))}
    value, beta, coefficient, _ = check_cuts(short, long, cuts)
    power = value
    for p in (2, 3):
        power = multiply(power, value)
        assert trace(power).get(p * beta, 0) == coefficient**p

for _ in range(35):
    size = random.randint(2, 5)
    short = tuple(random.randint(1, 4) for _ in range(size))
    others = tuple(random.randint(1, 4) for _ in range(size - 1))
    weight = sum(short) + 2 * sum(others)
    v = next(v for v in range(weight + 4, weight + 10)
             if (weight + 2 * v) % 3 == 0 and (sum(short) + sum(others) + v) % 2)
    long = (v,) + others
    projected = projected_trace(short, long, {0})
    valuation = min(trace(transfer_product(short, long)))
    assert valuation == min(projected) <= max(projected) <= weight + 2
    assert 3 * valuation < weight + 2 * v

print("Checked 176 cut congruences, 350 periodic coefficients, and 35 long-run exclusions.")
