"""Check the Laurent matrix identities and finite coefficient calculations in the notes."""

from collections import Counter
from math import inf


def monomial(degree, coefficient=1):
    return {degree: coefficient} if coefficient else {}


def add(*terms):
    result = Counter()
    for term in terms:
        result.update(term)
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def mul(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            result[i + j] += a * b
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def mat(*rows):
    return tuple(tuple(value if isinstance(value, dict) else monomial(0, value) for value in row)
                 for row in rows)


def product(*factors):
    value = factors[0]
    for right in factors[1:]:
        value = tuple(tuple(add(*(mul(a, b) for a, b in zip(row, column)))
                            for column in zip(*right)) for row in value)
    return value


def shift(matrix, degree):
    return tuple(tuple(mul(monomial(degree), entry) for entry in row) for row in matrix)


def negative_parameter(matrix):
    return tuple(tuple({degree: (-coefficient if degree % 2 else coefficient)
                        for degree, coefficient in entry.items()} for entry in row) for row in matrix)


def column_at(matrix, column, degree):
    return tuple(row[column].get(degree, 0) for row in matrix)


def column_min(matrix, column):
    return min((degree for row in matrix for degree in row[column]), default=inf)


t, u = monomial(1), monomial(-1)
identity = mat((1, 0, 0), (0, 1, 0), (0, 0, 1))

s1 = mat((monomial(1, -1), 1, 0), (0, 1, 0), (0, 0, 1))
s1_inv = mat((monomial(-1, -1), u, 0), (0, 1, 0), (0, 0, 1))
s2 = mat((1, 0, 0), (t, monomial(1, -1), 1), (0, 0, 1))
s2_inv = mat((1, 0, 0), (1, monomial(-1, -1), u), (0, 0, 1))
s3 = mat((1, 0, 0), (0, 1, 0), (0, t, monomial(1, -1)))
assert product(s1, s1_inv) == product(s2, s2_inv) == identity
a = product(s3, s1_inv)
b = product(s2, a, s2_inv)

# Witzel–Zaremsky. Variable t in these matrices denotes their q.
# The common multiple Pbar = (1+q²) P clears the denominator.
pbar = mat((add(monomial(0), monomial(2)), monomial(2), 0),
           (0, add(monomial(2), monomial(3, -1)), 0),
           (0, monomial(3, -1), add(monomial(1, -1), monomial(3, -1))))
f_inv = mat((u, 0, 0), (0, 1, 0), (0, 0, t))
k = mat((0, add(monomial(0, -1), monomial(1, -1)),
         add(monomial(-1, -1), monomial(0, -1), monomial(1, -1))),
        (0, add(u, monomial(0), t), add(monomial(-2), u, monomial(0), t)),
        (1, 0, 0))
assert product(negative_parameter(a), pbar) == product(pbar, f_inv)
assert product(negative_parameter(b), pbar) == product(pbar, k)

# Beridze–Bigelow–Traczyk. Call their B and A respectively h and c.
basis = mat((u, 0, 0), (0, 1, 0), (0, 1, -1))
h = mat((monomial(-1, -1), 1, 0), (0, 1, 0), (0, 1, monomial(1, -1)))
h_inv = mat((monomial(1, -1), t, 0), (0, 1, 0), (0, u, monomial(-1, -1)))
c = mat((0, 0, monomial(-1, -1)), (0, monomial(1, -1), add(t, monomial(-1, -1))),
        (-1, 0, add(monomial(0), monomial(-1, -1))))
turn = mat((-1, 1, 0), (-1, 0, 1), (-1, 0, 0))
turn_inv = mat((0, 0, -1), (1, 0, -1), (0, 1, -1))
assert product(a, basis) == product(basis, h)
assert product(b, basis) == product(basis, c)
assert product(turn, turn_inv) == product(turn, turn, turn, turn) == identity
assert product(h, h_inv) == identity
assert product(turn, h, turn_inv) == c
assert product(turn, turn, h, turn, turn) == h_inv

unit_positive = product(h, turn)
unit_negative = product(h, turn_inv)
square_negative = product(h, unit_negative)
e1 = mat((1,), (0,), (0,))
assert product(unit_positive, e1) == mat((add(u, monomial(0, -1)),), (-1,),
                                         (add(t, monomial(0, -1)),))
assert product(unit_negative, e1) == mat((1,), (1,), (1,))
assert product(square_negative, e1) == mat((add(monomial(0), monomial(-1, -1)),), (1,),
                                           (add(monomial(0), monomial(1, -1)),))
fixed = mat((add(monomial(0), monomial(1, -1), monomial(2)),),
            (add(monomial(2), monomial(1, -1)),), (monomial(2),))
assert product(unit_positive, unit_negative, fixed) == fixed

# Weighted transition on x=a+O(t), y,z=c*t^2+O(t^3).
w = shift(product(square_negative, square_negative, square_negative), 3)
assert min(column_min(w, column) for column in range(3)) == 0
assert tuple(column_at(w, column, 0) for column in range(3)) == (
    (1, 0, 0), (0, 0, 0), (-1, 1, 1)
)
assert column_at(w, 0, 1) == (-2, 0, 0)
assert column_at(w, 0, 2) == (2, 1, 1)

l = shift(product(unit_positive, square_negative, square_negative), 2)
assert tuple(column_min(l, column) for column in range(3)) == (0, 1, -2)
assert column_at(l, 0, 0) == column_at(l, 2, -2) == (1, 0, 0)
assert column_at(l, 0, 1)[1:] == column_at(l, 2, -1)[1:] == (-1, -1)

weighted_square = shift(product(square_negative, square_negative), 1)
assert tuple(column_min(weighted_square, column) for column in range(3)) == (0, 1, -2)
assert column_at(weighted_square, 0, 0) == (0, -1, -1)
assert column_at(weighted_square, 2, -2) == (1, 0, 0)

print("Verified both changes of basis and all displayed short-block and weighted coefficient identities.")
