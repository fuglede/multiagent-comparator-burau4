"""Check the exterior-square Laurent matrices and pole obstruction in exterior-turns.md."""

from itertools import combinations, product as words
import runpy


g = runpy.run_path("notes/free-group-ping-pong.py")
mat = g["mat"]
monomial = g["monomial"]
product = g["product"]
shift = g["shift"]
h, t, ti = g["h"], g["turn"], g["turn_inv"]
q, m = product(h, h, t), product(h, h, ti)
j, k = product(h, ti), product(h, t)

basis = mat((1, 0, 0), (0, monomial(2), monomial(3)), (0, monomial(2), 0))
inverse = mat((1, 0, 0), (0, 0, monomial(-2)),
              (0, monomial(-3), monomial(-3, -1)))
assert product(basis, inverse) == product(inverse, basis) == g["identity"]


def wedge(matrix):
    pairs = tuple(combinations(range(3), 2))
    return tuple(
        tuple(g["add"](g["mul"](matrix[i][u], matrix[l][v]),
                       g["mul"](monomial(0, -1), g["mul"](matrix[i][v], matrix[l][u])))
              for u, v in pairs)
        for i, l in pairs
    )


def normalized(scale, *word):
    result = shift(wedge(product(inverse, *word, basis)), scale)
    assert all(g["column_min"](result, col) >= 0 for col in range(3))
    return result


def coefficient(matrix, degree):
    return tuple(tuple(entry.get(degree, 0) for entry in row) for row in matrix)


p = normalized(1, q)
assert coefficient(p, 0) == ((0, 1, 0), (-1, 1, 0), (-1, 0, 0))
assert coefficient(p, 1) == ((1, -1, 0), (1, -1, 0), (0, 0, 0))
assert p[0][2] == {2: -1, 3: 1}
assert p[1][2] == {2: -1}
assert p[2] == ({0: -1}, {}, {})
p3 = product(p, p, p)
assert coefficient(p3, 0)[:2] == ((-1, 0, 0), (0, -1, 0))
assert coefficient(p3, 1)[:2] == ((1, 1, 0), (-1, 2, 0))

resets = [
    (6, (m, m, m), (1, 1), (-3, -2)),
    (3, (q, m), (1, 0), (0, 1)),
    (5, (q, m, m), (1, 0), (-1, 1)),
    (7, (q, m, m, m), (1, 0), (-2, 1)),
    (3, (h, m), (-1, -1), (1, 1)),
    (5, (h, m, m), (-1, -1), (2, 2)),
    (7, (h, m, m, m), (-1, -1), (3, 3)),
    (3, (j, m), (-1, 0), (1, 0)),
    (5, (j, m, m), (-1, 0), (2, 0)),
]
for scale, word, constant_pair, linear_pair in resets:
    matrix = normalized(scale, *word)
    assert g["column_min"](matrix, 1) >= 3
    assert g["column_min"](matrix, 2) >= 4
    assert tuple(row[0] for row in coefficient(matrix, 0)[:2]) == constant_pair
    assert tuple(row[0] for row in coefficient(matrix, 1)[:2]) == linear_pair

y = normalized(1, h)
assert y == mat(({0: -1, 1: 1}, {1: -1}, {5: 1}),
                (-1, 0, {4: -1}), (0, 0, {2: -1}))

negative_unit = normalized(1, j)
positive_unit = normalized(2, k)
assert negative_unit == mat((-1, {3: -1}, {4: -1, 5: 1}),
                            (0, {2: 1}, {3: 1, 4: -1}), (0, 1, {2: -1}))
assert positive_unit == mat(({2: 1, 3: -1}, {2: -1, 3: 1}, {4: 1}),
                            ({1: -1, 2: 1}, {2: -1}, 0), (1, 0, 0))

# K after P² puts the pair in degree one. J applied to that pair-scaled
# state raises the unnormalized pair valuation and produces a double pole.
seed = mat((1,), (0,), (0,))
before = shift(product(positive_unit, p, p, seed), -1)
assert coefficient(before, -1) == ((0,), (0,), (-1,))
assert coefficient(before, 0)[:2] == ((0,), (1,))
assert coefficient(before, 1)[0] == (0,)
assert coefficient(before, 2)[0] == (1,)
after = product(negative_unit, before)
assert coefficient(after, 0) == ((0,), (0,), (1,))
assert coefficient(after, 1)[:2] == ((0,), (0,))
assert coefficient(after, 2)[:2] == ((-1,), (0,))
assert coefficient(after, 3)[1] == (1,)
assert {d for row in after[:2] for d in row[0] if d < 2} == set()

# This is a shortest local excess in this particular orbit. Compute the
# actual change of first-pair valuation for every shorter action prefix.
unit_mixed = {"P": (p, 1), "J": (negative_unit, 1), "K": (positive_unit, 2)}
for length in range(1, 4):
    for program in words(tuple(unit_mixed), repeat=length):
        column = seed
        for letter in program:
            operation, nominal = unit_mixed[letter]
            column = product(operation, column)
            loss = min(degree for row in column[:2] for degree in row[0])
            assert loss <= nominal
            column = shift(column, -loss)

# H^4T = H²Q gives an obstruction to assuming a first-order-only
# reset after a bare high positive turn. W produces U_1; apply
# P², then Y², then P² in action order.
w = normalized(6, m, m, m)
column = shift(product(y, p, p, w, seed), -1)
assert coefficient(column, 0)[:2] == ((-1,), (-2,))
column = product(y, column)
assert coefficient(column, 0)[:2] == ((1,), (1,))
assert coefficient(column, 1)[1][0] - coefficient(column, 1)[0][0] == -1
column = product(p, p, column)
assert coefficient(column, 0)[:2] == ((0,), (-1,))
assert coefficient(column, 1)[0] == (0,)

print("Verified all exterior-square coefficient data and two exact wedge reset obstructions.")
