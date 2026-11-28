"""Sparse exact Laurent arithmetic used by the phase replays."""

from collections import defaultdict
from fractions import Fraction


def clean(terms):
    return {power: coefficient for power, coefficient in terms.items() if coefficient}


def add(*polynomials):
    result = defaultdict(int)
    for polynomial in polynomials:
        for power, coefficient in polynomial.items():
            result[power] += coefficient
    return clean(result)


def scale(p, factor):
    return clean({power: factor*coefficient for power, coefficient in p.items()})


def bar(p):
    return {-power: coefficient for power, coefficient in p.items()}


def shift(p, offset):
    return {power+offset: coefficient for power, coefficient in p.items()}


def multiply(p, q):
    result = defaultdict(int)
    for i, a in p.items():
        for j, b in q.items():
            result[i+j] += a*b
    return clean(result)


def norm(p):
    return multiply(p, bar(p))


def divide(dividend, divisor):
    if not dividend:
        return {}, {}
    low = min(dividend)
    first = min(divisor)
    remainder = shift(dividend, -low)
    denominator = shift(divisor, -first)
    degree = max(denominator)
    quotient = {}
    while remainder and max(remainder) >= degree:
        lead = max(remainder)
        scalar = Fraction(remainder[lead], denominator[degree])
        quotient[lead-degree+low-first] = scalar
        remainder = add(remainder, scale(shift(denominator, lead-degree), -scalar))
    return quotient, remainder
