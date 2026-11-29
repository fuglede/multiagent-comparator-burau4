"""Check the quadratic normalized pairing against unwound Artin words."""

from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import factorial
from pathlib import Path
from random import Random
from runpy import run_path

source = run_path(str(Path(__file__).with_name("fold-outer-pairing-hnn.py")))
pairing = source["pairing"]
stable_length = source["stable_length"]
reduce_word = source["RED"]


def folding_word(labels, exponent):
    word = []
    height = 0
    for h, m in [*labels, (exponent, 0)]:
        step = h - height
        word.extend([2 if step >= 0 else -2] * abs(step))
        word.extend([1 if m >= 0 else -1] * abs(m))
        height = h
    return reduce_word(word)


def interaction(exponent, h, k):
    n, d = k-h, exponent-k
    x, y = h*h-1, -h*h-2*h
    a, b = d*d-1, 2*d-d*d
    return x*((1-n*n)*a + (-n*n-2*n)*b) + y*((2*n-n*n)*a + (1-n*n)*b)


def doubled_quadratic(labels, exponent):
    return (sum(m*m*interaction(exponent, h, h) for h, m in labels)
            + 2*sum(m*n*interaction(exponent, h, k)
                    for (h, m), (k, n) in combinations(labels, 2)))


def check(labels, exponent):
    word = folding_word(labels, exponent)
    result = pairing(word, 1)
    # t = -exp(x) in the original Laurent pairing
    derivatives = [sum(c*(-1)**(d % 2)*d**k for d, c in result.items())
                   for k in range(4)]
    assert derivatives[:2] == [0, 0]
    expected = Fraction(derivatives[3], 3) - Fraction(derivatives[2], 2)
    assert doubled_quadratic(labels, exponent) == expected
    return word, result


rng = Random(18271)
for exponent in (-1, 1):
    for _ in range(180):
        labels = [(rng.randint(-5, 5), rng.randint(-4, 4))
                  for _ in range(rng.randint(0, 7))]
        check(labels, exponent)
print("Matched the quadratic formula on 360 original Artin pairings.")

for exponent, ordered in ((1, (1,-1)), (-1, (-2,0))):
    allowed = (-1,0,1) if exponent == 1 else (-2,-1,0)
    for h in allowed:
        for k in allowed:
            assert interaction(exponent, h, k) == (72 if (h,k) == ordered else 0)
    for _ in range(125):
        sign = rng.choice((1,-1))
        labels = [(rng.choice(allowed), sign*rng.randint(1, 3))
                  for _ in range(rng.randint(0, 10))]
        word, result = check(labels, exponent)
        has_order = any((h,k) == ordered for (h,_), (k,_) in combinations(labels, 2))
        assert bool(result) == has_order == (stable_length(word) > 1)
print("Verified 250 same-sign cases at the three special heights.")

labels = [(1,1),(-1,1),(1,-2),(-1,1)]
assert doubled_quadratic(labels, 1) == 0
word, polynomial = check(labels, 1)
assert stable_length(word) > 1 and polynomial
print("An ordered mixed-sign fixture vanishes to quadratic order and has",
      len(polynomial), "nonzero Laurent terms.")


def x_coefficient(poly, order):
    return Fraction(sum(c*(-1)**(d % 2)*d**order for d, c in poly.items()),
                    factorial(order))


def cubic_numerator(a, b, c, d):
    return (a*b*(a-b) + a*d*(a-d) + c*d*(c-d)
            + 2*(-a*b*c - a*b*d + a*c*d + b*c*d))


def b_constant_power(n):
    return ((1-n*n, -n*n-2*n, -2*n*(n+1)),
            (2*n-n*n, 1-n*n, -2*n*(n-1)),
            (n*n-n, n*n+n, 2*n*n+1))


def int_product(left, right):
    return tuple(tuple(sum(a*b for a, b in zip(row, column))
                       for column in zip(*right)) for row in left)


diag = ((-1, 0, 0), (0, 1, 0), (0, 0, 0))
pivots = {h: reduce(int_product, (b_constant_power(h), diag, b_constant_power(-h)))
          for h in (-1, 1)}
triple_terms = {(-1,1,-1): 72, (1,1,-1): 72, (1,-1,-1): -72, (1,-1,1): -72}

for h in pivots:
    for k in pivots:
        for l in pivots:
            value = reduce(int_product, (pivots[h], pivots[k], pivots[l], b_constant_power(1)))
            assert value[0][0] == triple_terms.get((h,k,l), 0)

signs = (-4, -3, -2, -1, 1, 2, 3, 4)
for _ in range(80):
    a, b, c, d = (rng.choice(signs) for _ in range(4))
    _, exact = check([(1,a),(-1,b),(1,c),(-1,d)], 1)
    quadratic = 72*(a*(b+d) + c*d)
    assert 36*cubic_numerator(a,b,c,d) == x_coefficient(exact, 4) - Fraction(quadratic, 2)

for a, b in ((1,1), (1,2), (2,1), (-1,2), (2,-1), (3,1)):
    _, exact = check([(1,a),(-1,b),(1,-a-b),(-1,a)], 1)
    assert all(x_coefficient(exact, order) == 0 for order in range(5))
    assert x_coefficient(exact, 5) == 3456*a*a*b*(a+b)
print("Verified the cubic interaction and the two determining quartic evaluations.")
