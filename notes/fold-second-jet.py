"""Check quadratic and cubic Taylor coefficients in the challenge folding basis."""

from fractions import Fraction
from math import comb
from pathlib import Path
from runpy import run_path


laurent = run_path(str(Path(__file__).with_name("free-group-ping-pong.py")))
product = laurent["product"]
identity = laurent["identity"]
s3_inverse = laurent["mat"]((1, 0, 0), (0, 1, 0), (0, 1, laurent["monomial"](-1, -1)))
a_inverse = product(laurent["s1"], s3_inverse)
b_inverse = product(laurent["s2"], a_inverse, laurent["s2_inv"])
a = laurent["a"], a_inverse
b = laurent["b"], b_inverse
for matrix, inverse in (a, b):
    assert product(matrix, inverse) == product(inverse, matrix) == identity


def commutator(left, right):
    x, xi = left
    y, yi = right
    return product(x, y, xi, yi), product(y, x, yi, xi)


def binomial(exponent, degree):
    if exponent < 0:
        return (-1) ** degree * comb(degree - exponent - 1, degree)
    return comb(exponent, degree)


def coefficient(matrix, degree):
    return tuple(
        sum(value * (-1) ** ((exponent - degree) % 2) * binomial(exponent, degree)
            for exponent, value in entry.items())
        for row in matrix for entry in row
    )


def rank(vectors):
    pivots = {}
    for vector in vectors:
        row = list(map(Fraction, vector))
        for column, pivot in pivots.items():
            multiplier = row[column]
            row = [entry - multiplier * leading for entry, leading in zip(row, pivot)]
        for column, entry in enumerate(row):
            if entry:
                pivots[column] = [value / entry for value in row]
                break
    return len(pivots)


levels = {2: {"": commutator(a, b)}}
for weight in range(3, 7):
    levels[weight] = {
        suffix + letter: commutator(matrix, generator)
        for suffix, matrix in levels[weight - 1].items()
        for letter, generator in (("a", a), ("b", b))
    }

coefficients = {}
for weight in (4, 5, 6):
    for letters, (matrix, _) in levels[weight].items():
        assert coefficient(matrix, 0) == coefficient(identity, 0)
        assert not any(coefficient(matrix, 1))
        coefficients[letters] = coefficient(matrix, 2)

axes = tuple(coefficients[letters] for letters in ("aa", "ab", "bb", "aba", "abb"))
assert tuple(zip(*axes)) == (
    (0, -6, 6, 0, 12),
    (18, -24, 6, -12, 12),
    (0, 6, -6, 0, -12),
    (0, 0, -24, 0, 0),
    (0, -12, -24, 0, 0),
    (0, 0, 24, 0, 0),
    (0, -18, -18, 0, 12),
    (-6, -48, -18, -12, 12),
    (0, 18, 18, 0, -12),
)
assert rank(axes) == 5
mixed_a, mixed_b = axes[-2:]
assert coefficients["ba"] == tuple(
    value - 3 * x + 3 * y for value, x, y in zip(coefficients["ab"], mixed_a, mixed_b)
)
fifth_coordinates = {
    "aaa": (0, 0), "aab": (-2, 0), "aba": (1, 0), "abb": (0, 1),
    "baa": (1, 0), "bab": (0, 1), "bba": (0, -2), "bbb": (0, 0),
}
for letters, (m, n) in fifth_coordinates.items():
    assert coefficients[letters] == tuple(m * x + n * y for x, y in zip(mixed_a, mixed_b))
assert all(not any(coefficients[letters]) for letters in levels[6])

blind, _ = levels[5]["aaa"]
assert not any(coefficients["aaa"])
assert coefficient(blind, 3)[1] == -6

# In the affine quotient modulo 32, [a,b] is translation by 2.
def affine_displacement(letters):
    displacement = 2
    for letter in letters:
        displacement = (-2 * displacement) % 32 if letter == 'a' else 0
    return displacement


assert affine_displacement("aaa") == 16
assert all(affine_displacement(letters) == 0 for letters in levels[6])
print("Verified the five independent quadratic columns, weight-six vanishing and the cubic witness.")
