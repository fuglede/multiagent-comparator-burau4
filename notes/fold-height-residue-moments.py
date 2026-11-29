"""Replay the two monomial specializations for arbitrary signed heights."""

from functools import cache, reduce
from itertools import combinations
from pathlib import Path
from random import Random
from runpy import run_path

local = Path(__file__).with_name("modular-witnesses.py")
arithmetic = run_path(str(local))
multiply, dot, identity, burau = (arithmetic[k] for k in
                                 ("multiply", "dot", "IDENTITY", "burau"))
zero, one, t, u = (arithmetic[k] for k in ("ZERO", "ONE", "T", "T_INV"))
S = ((zero, one, zero), (one, zero, zero), (zero, zero, one))
E = ((one, zero, zero),
     (zero, {-1: 1, 0: -1, 1: 1}, {-2: -1, -1: 1, 0: -1, 1: 1}),
     (zero, {0: 1, 1: -1}, {-1: -1, 0: 1, 1: -1}))
B = multiply(S, E)
Binv = multiply(E, S)
assert multiply(B, Binv) == identity and multiply(Binv, B) == identity


@cache
def b_power(n):
    factor = B if n >= 0 else Binv
    return reduce(multiply, (factor for _ in range(abs(n))), identity)


def a_power(n):
    sign = (-1)**(n % 2)
    return (({-n: sign}, zero, zero), (zero, {n: sign}, zero), (zero, zero, one))


def fold_height(labels):
    factors = (factor for h, m in labels for factor in (b_power(h), a_power(m), b_power(-h)))
    return reduce(multiply, factors, identity)


sixth_roots = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def value_and_scaled_derivative(poly, powers):
    value = [0, 0]
    derivative = [0, 0]
    for degree, coefficient in poly.items():
        c, d = powers[degree % len(powers)]
        value[0] += c * coefficient
        value[1] += d * coefficient
        derivative[0] += c * degree * coefficient
        derivative[1] += d * degree * coefficient
    return tuple(value), tuple(derivative)


def check(labels):
    word = fold_height(labels)
    for powers, b_perm in ((((1, 0),), (1, 0, 2)), (sixth_roots, (1, 2, 0))):
        axis = (-1, 1, 0)
        predicted = [0, 0, 0]
        for height, m in labels:
            shift = height % (2 if len(powers) == 1 else 3)
            values = list(axis)
            for _ in range(shift):
                moved = [0, 0, 0]
                for j in range(3):
                    moved[b_perm[j]] = values[j]
                values = moved
            for j in range(3):
                predicted[j] += m * values[j]
        for i in range(3):
            value, derivative = value_and_scaled_derivative(word[i][i], powers)
            assert value != (0, 0)
            assert derivative == tuple(predicted[i] * x for x in value)
            for j in range(3):
                if i != j:
                    assert value_and_scaled_derivative(word[i][j], powers)[0] == (0, 0)


rng = Random(3145)
for _ in range(120):
    labels = [(rng.randint(-5, 5), rng.randint(-4, 4))
              for _ in range(rng.randint(0, 6))]
    check(labels)
print("Matched both exact monomial derivative formulas on 120 height-labelled words.")

# The determinant argument for five heights is checked on a small interval.
for heights in combinations(range(-5, 9), 5):
    even = [h for h in heights if h % 2 == 0]
    odd = [h for h in heights if h % 2]
    minority = min((even, odd), key=len)
    if len(minority) != 2:
        continue
    a, b = minority
    majority = [h for h in heights if h not in minority]
    elementary1 = sum(majority)
    elementary2 = sum(x*y for x,y in combinations(majority, 2))
    quotient = a*a + a*b + b*b - elementary1*(a+b) + elementary2
    assert quotient % 2 == 1

polynomial = reduce(lambda p, q: dot((p,), (q,)),
                    ({0:-1, 1:1},) * 4 + ({0:1, 1:1}, {0:1, 1:1, 2:1}), one)
assert min(polynomial) == 0 and max(polynomial) == 7
labels = sorted(polynomial.items())
assert all(sum(m*h**k for h,m in labels) == 0 for k in range(4))
assert all(sum(m for h,m in labels if h % n == r) == 0
           for n in (2,3) for r in range(n))
check(labels)
assert fold_height(labels) != identity

# Replay the width-seven fixture in the original Artin convention.
a, b = (3, -1), (2, 3, -1, -2)
inverse, reduce_word = arithmetic["inverse"], arithmetic["reduce_word"]
spelling = []
last = 0
for h, m in labels:
    spelling.extend(b * (h-last))
    spelling.extend((a if m > 0 else inverse(a)) * abs(m))
    last = h
spelling.extend(inverse(b) * last)
assert burau(reduce_word(spelling)) != identity
print("Verified the five-height parity determinant and the width-seven fixture:", labels)

# The first possible support spans of antisymmetric half-turn polynomials.
for exponent in (8, 9):
    factors = ({0: -1, 1: 1},) * 5 + ({0: 1, 1: 1},) * (1 + exponent % 2)
    factors += ({0: 1, 1: 1, 2: 1},)
    polynomial = reduce(lambda p, q: dot((p,), (q,)), factors, one)
    assert max(polynomial) == exponent
    assert polynomial == {exponent-h: -m for h, m in polynomial.items()}
    first_half = [(h, m) for h, m in sorted(polynomial.items()) if 2*h < exponent]
    G = multiply(multiply(fold_height(first_half), b_power(exponent)), S)
    assert multiply(G, G) != identity
print("Checked nonidentity half-turn squares at the first allowed spans eight and nine.")
