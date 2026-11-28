"""Exact Laurent and affine-lattice arithmetic for the pairing replay."""

from math import gcd
from pathlib import Path
from runpy import run_path

outer = run_path(str(Path(__file__).resolve().parents[1] / "fold-outer-pairing.py"))
MUL = outer["base"]["multiply"]
DOT = outer["base"]["arithmetic"]["dot"]
INVERSE = outer["INV"]

def polynomial_add(left, right, factor=1):
    result = dict(left)
    for degree, coefficient in right.items():
        result[degree] = result.get(degree, 0) + factor * coefficient
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def power(word, exponent):
    return (word if exponent >= 0 else INVERSE(word)) * abs(exponent)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def combine(coefficients, vectors, ambient):
    return tuple(sum(c * x for c, x in zip(coefficients, components))
                 for components in zip(*vectors)) if vectors else (0,) * ambient


def add(left, right):
    return tuple(x + y for x, y in zip(left, right))


def unit(size, index):
    return tuple(int(i == index) for i in range(size))


def bezout(a, b):
    x, y = abs(a), abs(b)
    u, up = 1, 0
    v, vp = 0, 1
    while y:
        q, remainder = divmod(x, y)
        x, y = y, remainder
        u, up = up, u - q * up
        v, vp = vp, v - q * vp
    return x, (u if a >= 0 else -u), (v if b >= 0 else -v)


def integer_hyperplane(normal, rhs):
    """Parametrize all integer solutions of a nonzero equation using unimodular columns."""
    size = len(normal)
    values = list(normal)
    columns = [unit(size, i) for i in range(size)]
    for i in range(1, size):
        a, b = values[0], values[i]
        if b == 0:
            continue
        g, u, v = bezout(a, b)
        first, other = columns[0], columns[i]
        columns[0] = combine((u, v), (first, other), size)
        columns[i] = combine((-b // g, a // g), (first, other), size)
        values[0] = g
    pivot = values[0]
    if rhs % pivot:
        return None
    return tuple(rhs // pivot * x for x in columns[0]), columns[1:]


def primitive_equation(normal, rhs):
    g = gcd(*normal)
    if g == 0 or rhs % g:
        return None
    if next(coefficient for coefficient in normal if coefficient) < 0:
        g = -g
    return tuple(coefficient // g for coefficient in normal), rhs // g


def restrict(terms, base, basis):
    result = {}
    for (slope, degree), coefficient in terms.items():
        new_term = tuple(dot(slope, v) for v in basis), degree + dot(slope, base)
        combined = add(result.get(new_term, (0,) * len(coefficient)), coefficient)
        if any(combined):
            result[new_term] = combined
        else:
            result.pop(new_term, None)
    return result


def specialized_constraints(terms, size):
    """Every zero Laurent polynomial has zero value and derivative at ±1."""
    if not terms:
        return []
    width = len(next(iter(terms.values())))
    equations = []
    for at_negative in (False, True):
        totals = [0] * width
        constants = [0] * width
        coefficients = [[0] * size for _ in range(width)]
        for (slope, degree), pair in terms.items():
            value_sign = -1 if at_negative and degree % 2 else 1
            derivative_sign = -value_sign if at_negative else value_sign
            for index, coefficient in enumerate(pair):
                totals[index] += coefficient * value_sign
                weight = coefficient * derivative_sign
                constants[index] += weight * degree
                for column, entry in enumerate(slope):
                    coefficients[index][column] += weight * entry
        if any(totals):
            return None
        equations.extend((tuple(row), -constant) for row, constant in zip(coefficients, constants))
    return equations


def evaluation(terms, parameters):
    return restrict(terms, parameters, ())
