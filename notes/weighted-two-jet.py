"""Verify the exact two-jet coefficient transitions in weighted Laurent coordinates."""

from pathlib import Path
from runpy import run_path

ping_pong = run_path(str(Path(__file__).with_name("free-group-ping-pong.py")))
mat = ping_pong["mat"]
monomial = ping_pong["monomial"]
product = ping_pong["product"]
shift = ping_pong["shift"]
column_min = ping_pong["column_min"]
column_at = ping_pong["column_at"]
identity = ping_pong["identity"]
h = ping_pong["h"]
unit_positive = ping_pong["unit_positive"]
square_negative = ping_pong["square_negative"]

q = product(h, unit_positive)
m = square_negative

# (x, z / t², (y-z) / t³) are the coordinates of D in this basis.
weighted = mat((1, 0, 0), (0, monomial(2), monomial(3)), (0, monomial(2), 0))
weighted_inv = mat((1, 0, 0), (0, 0, monomial(-2)),
                   (0, monomial(-3), monomial(-3, -1)))
assert product(weighted, weighted_inv) == identity

def conjugated(power, *factors):
    return shift(product(weighted_inv, *factors, weighted), power)

def coefficient(matrix, degree):
    return tuple(tuple(entry.get(degree, 0) for entry in row) for row in matrix)

w = conjugated(3, m, m, m)
r = conjugated(3, h, h, m, m)
p = conjugated(2, q)
s = conjugated(3, q, m, m)
v = conjugated(3, q, m)
for matrix in (w, r, p, s, v):
    assert min(column_min(matrix, column) for column in range(3)) == 0

assert coefficient(w, 0)[:2] == ((1, 0, 0), (1, 1, 0))
assert coefficient(w, 1)[:2] == ((-2, 0, 0), (-3, -1, 0))
assert coefficient(r, 0)[:2] == ((0, 1, 0), (-1, 0, 0))
assert coefficient(r, 1)[:2] == ((0, -1, 0), (1, -1, 0))

assert all(row == (-1, 0, 0) for row in coefficient(p, 0))
assert coefficient(p, 1)[:2] == ((1, 0, 0), (1, 0, 0))
for degree in range(3):
    first, lower = coefficient(p, degree)[:2]
    assert first == lower

assert all(row == (-1, -1, 0) for row in coefficient(s, 0))
assert coefficient(s, 1)[:2] == ((2, 1, 0), (3, 1, 0))
assert all(row == (1, 0, 0) for row in coefficient(v, 0))
assert all(row == (-1, 1, 0) for row in coefficient(v, 1))
assert coefficient(v, 2)[:2] == ((1, -2, 0), (0, -2, 0))


# Test the loss from a nominal S reset followed by R, W, R.
operators = {"W": w, "R": r, "S": s}
seed = mat((1,), (1,), (0,))
vector = seed
for name in "WWWRWRSRWR":
    vector = product(operators[name], vector)
assert column_at(vector, 0, 0)[:2] == (0, -1)
assert column_at(vector, 0, 1)[:2] == (0, -3)
value = product(p, vector)
assert column_min(value, 0) == 2
assert column_at(value, 0, 2) == (53, 53, 53)

# A longer positive turn H⁴T gives U=t²H² after the ordinary Q.
u_reset = conjugated(2, h, h)
before = product(r, u_reset, p, seed)
assert before[0][0].get(0, 0) == before[0][0].get(1, 0) == 0
value = product(p, before)
assert column_min(value, 0) == 2
assert column_at(value, 0, 2) == (2, 2, 2)

print("Verified the weighted two-jet transitions and both two-loss examples.")
