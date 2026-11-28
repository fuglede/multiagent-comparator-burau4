"""Replay the Laurent HNN transition and local norm graph examples."""

from math import inf
from runpy import run_path

arithmetic = run_path("notes/free-group-ping-pong.py")
mat, product, monomial, add, multiply = (
    arithmetic[name] for name in ("mat", "product", "monomial", "add", "mul")
)
A, B = arithmetic["a"], arithmetic["b"]
s3_inverse = mat((1, 0, 0), (0, 1, 0), (0, 1, monomial(-1, -1)))
a_inverse = product(arithmetic["s1"], s3_inverse)
b_inverse = product(arithmetic["s2"], a_inverse, arithmetic["s2_inv"])
C = product(b_inverse, A, B)
c_inverse = product(b_inverse, a_inverse, B)
operators = {"a": A, "A": a_inverse, "c": C, "C": c_inverse, "b": B, "B": b_inverse}
u, t = monomial(-1), monomial(1)
one_plus_t = {0: 1, 1: 1}
ell = mat((1,), (0,), (0,))
d_a = mat((0,), (0,), (t,))
n_a = mat((1,), (one_plus_t,), (t,))
d_c = product(b_inverse, ell)
n_c = product(b_inverse, n_a)


def scale(p, vector):
    return tuple(tuple(multiply(p, e) for e in row) for row in vector)


def vector_add(x, y):
    return tuple(tuple(add(a, b) for a, b in zip(rx, ry)) for rx, ry in zip(x, y))


assert product(B, ell) == d_a
assert product(A, ell) == scale(monomial(-1, -1), ell)
assert product(A, d_a) == scale(monomial(1, -1), d_a)
assert product(A, n_a) == n_a
assert product(C, ell) == scale(monomial(1, -1), ell)
assert product(C, d_c) == scale(monomial(-1, -1), d_c)
assert product(C, n_c) == n_c

integral_basis = mat((1, 0, 1), (0, 0, one_plus_t), (0, t, t))
parameter_sum = {-1: 1, 1: 1}
b_integral = mat(
    (0, add(parameter_sum, monomial(0, -1)), multiply(parameter_sum, {0: 1, -1: -1})),
    (1, 0, 0),
    (0, {0: 1, 1: -1}, add(monomial(0), {-1: -1, 1: -1})),
)
assert product(B, integral_basis) == product(integral_basis, b_integral)

upper_left = {1: 1, 0: -1, -1: 1}
lower_left = {0: 1, 2: -1}
lower_right = {0: 1, 1: -1, -1: -1}
upper_right_num = multiply({0: -1, 1: 1}, {0: 1, -2: 1})
assert scale(one_plus_t, d_c) == vector_add(
    scale(multiply(one_plus_t, upper_left), d_a), scale(lower_left, n_a))
assert n_c == vector_add(scale(upper_right_num, d_a), scale(lower_right, n_a))
assert add(
    multiply(multiply(one_plus_t, upper_left), lower_right),
    multiply(monomial(0, -1), multiply(upper_right_num, lower_left)),
) == multiply(monomial(0, -1), one_plus_t)

entries = (
    (multiply(one_plus_t, upper_left), upper_right_num),
    (multiply(one_plus_t, lower_left), multiply(one_plus_t, lower_right)),
)
assert tuple(tuple(1 - max(entry) for entry in row) for row in entries) == ((-1, 0), (-2, -1))
assert tuple(tuple(min(entry) for entry in row) for row in entries) == ((-1, -2), (0, -1))


def infinity_order(polynomial):
    return -max(polynomial) if polynomial else inf


def t_infinity(vector, frame):
    if frame == "c":
        leading, edge, middle = t_infinity(product(B, vector), "a")
        return edge, leading, middle
    x, y, z = (row[0] for row in vector)
    x_num = add(multiply(one_plus_t, x), multiply(monomial(0, -1), y))
    d_num = add(multiply(one_plus_t, z), multiply(monomial(1, -1), y))
    return infinity_order(x_num), infinity_order(d_num) + 1, infinity_order(y)


def t_zero(v, frame):
    if frame == "c":
        l, d, m = t_zero(product(B, v), "a")
        return d, l, m
    x, y, z = (row[0] for row in v)
    x_num = add(multiply(one_plus_t, x), multiply(monomial(0, -1), y))
    d_num = add(multiply(one_plus_t, z), multiply(monomial(1, -1), y))
    return min(x_num, default=inf) + 1, min(d_num, default=inf), min(y)


def run(action):
    v = ell
    for letter in action:
        v = product(operators[letter], v)
    return v


v = run("bbAb")
assert t_infinity(v, "a") == t_infinity(v, "c") == (-3, -3, -3)
assert t_zero(v, "a") == (-1, 1, -1)
assert t_zero(v, "c") == (-1, -2, -2)

v = run("bbbbbab")
assert t_infinity(v, "a") == t_infinity(v, "c") == (-3, -4, -4)
assert t_zero(v, "a") == t_zero(v, "c") == (-4, -4, -4)


def widths(v):
    x, y, z = (row[0] for row in v)
    support = set(x) | set(y) | set(z)
    root_pairing = add(multiply(one_plus_t, x), multiply(monomial(0, -1), y))
    return max(support) - min(support), max(root_pairing) - min(root_pairing)


assert widths(product(*((B,) * 4), ell)) == (7, 7)
assert widths(product(*((B,) * 5), ell)) == (9, 9)
assert widths(product(*((B,) * 5), C, B, ell)) == (8, 8)


# Here the polynomial variable is s and conjugation fixes Q[s].
local_s = {1: 1}
local_hexagon = (
    ({0: 1}, {}, {}), ({}, {0: 1}, {}), ({0: 1}, {}, {0: 1}),
    ({1: -1}, {0: 1}, {0: 1}), ({0: 1}, {1: 2}, {0: -1}),
    ({}, {0: 1}, {0: 2}),
)


def local_pair(left, right):
    return add(multiply(left[0], right[0]), multiply(left[1], right[1]),
               multiply(local_s, multiply(left[2], right[2])))


assert all(local_pair(v, v).get(0) == 1 for v in local_hexagon)
assert all(not local_pair(v, local_hexagon[(i + 1) % 6])
           for i, v in enumerate(local_hexagon))
assert all(local_pair(v, local_hexagon[(i + 2) % 6])
           for i, v in enumerate(local_hexagon))

# Substitute s -> 4*s and scale the third coordinate by two.
integral_hexagon = tuple(
    tuple({degree: value * 4**degree * (2 if i == 2 else 1)
           for degree, value in coordinate.items()}
          for i, coordinate in enumerate(vector))
    for vector in local_hexagon
)
assert all(not local_pair(v, integral_hexagon[(i + 1) % 6])
           for i, v in enumerate(integral_hexagon))
assert all(local_pair(v, integral_hexagon[(i + 2) % 6])
           for i, v in enumerate(integral_hexagon))
assert all(add(local_pair(v, v), {0: -1}).get(0, 0) == 0 and
           all(value % 4 == 0 for value in add(local_pair(v, v), {0: -1}).values())
           for v in integral_hexagon)

print("Verified the HNN frames, both cancellations, the bandwidth reversal, and both local hexagons.")
