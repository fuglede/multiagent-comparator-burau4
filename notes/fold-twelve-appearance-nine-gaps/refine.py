"""Recheck the three affine residual profiles for shape 101010000."""

from itertools import product
from math import isqrt, lcm

ORDER = 11
MODULUS = 950000063
ROOT = 404345829
SHAPE = (1, 0, 1, 0, 1, 0, 0, 0, 0)
IDENTITY = (1, 0, 0, 0, 1, 0, 0, 0, 1)
SWAP = (0, 1, 0, 1, 0, 0, 0, 0, 1)


def multiply(a, b):
    return tuple(
        (a[3*i]*b[j] + a[3*i+1]*b[3+j] + a[3*i+2]*b[6+j]) % MODULUS
        for i in range(3) for j in range(3)
    )


def build_turns():
    assert all(MODULUS % n for n in range(2, isqrt(MODULUS) + 1))
    assert ROOT != 1 and pow(ROOT, ORDER, MODULUS) == 1
    powers = [pow(ROOT, i, MODULUS) for i in range(ORDER)]
    inv = powers[-1]
    reflection = (
        1, 0, 0, 0, (-ROOT-1-inv) % MODULUS,
        (-ROOT-1-inv-inv*inv) % MODULUS,
        0, (1+ROOT) % MODULUS, (ROOT+1+inv) % MODULUS,
    )
    assert multiply(reflection, reflection) == IDENTITY
    axes = [(powers[-a % ORDER], 0, 0, 0, powers[a], 0, 0, 0, 1)
            for a in range(ORDER)]
    turns = {}
    for count in (0, 1):
        for a in range(ORDER):
            for m in range(ORDER) if count else (0,):
                block = multiply(axes[a], reflection)
                if count:
                    block = multiply(multiply(block, axes[m]), reflection)
                turns[count, a, m] = multiply(multiply(block, axes[(-a-m) % ORDER]), SWAP)
    return turns


def passes(exponents, turns):
    interiors = iter(exponents[:3])
    value = IDENTITY
    for count, phase in zip(SHAPE, (0, *exponents[3:])):
        value = multiply(value, turns[count, phase, next(interiors) if count else 0])
    return (value[0] + value[4] + value[8]) % MODULUS == 1 and (
        multiply(value, value) == IDENTITY
    )


def field_profiles(rows, turns):
    free = [i for i in range(11) if any(row[i] for row in rows)]

    def rem(value):
        return value.numerator * pow(value.denominator, -1, ORDER) % ORDER

    coefficients = [[(j, rem(row[i])) for j, i in enumerate(free) if row[i]] for row in rows]
    constants = [rem(row[11]) for row in rows]
    accepted = set()
    for values in product(range(ORDER), repeat=len(free)):
        exponents = tuple((c + sum(values[j]*v for j,v in terms)) % ORDER
                          for c, terms in zip(constants, coefficients))
        if passes(exponents, turns):
            accepted.add(exponents)
    return sorted(accepted)


def prior_rows(parameters):
    for index, expression in enumerate(parameters):
        relation = list(expression)
        relation[index] -= 1
        scale = lcm(*(c.denominator for c in relation))
        yield [int(scale*c) for c in relation]
