"""Replay four signed-height jet coordinates in the original Artin frame."""

from random import Random
from runpy import run_path

local = run_path("notes/fold-first-pairing-jet.py")
mat, product, identity, add, multiply, pivot = (
    local[name] for name in ("mat", "product", "identity", "add", "multiply", "pivot")
)
third = mat((1,), ({0: 1, 1: 1},), ({1: 1},))


def second_coefficient(poly):
    return sum(c * (d * (d - 1) // 2) * (-1 if d % 2 else 1)
               for d, c in poly.items())


def check(labels):
    matrix = product(identity, *(pivot(h, m) for h, m in labels))
    original_first = add(matrix[1][0], multiply({0: -1, 1: -1}, matrix[0][0]))
    original_third = product(matrix, third)[1][0]
    moments = tuple(sum(m * h**k for h, m in labels) for k in range(4))
    m0, _, m2, m3 = moments
    assert second_coefficient(original_first) == -(m0 - 6*m2 - 4*m3)
    assert second_coefficient(original_third) == 8*m3
    return matrix, moments


fixture = list(enumerate((1, -4, 6, -4, 1)))
matrix, moments = check(fixture)
assert moments == (0, 0, 0, 0)
assert matrix != identity
random = Random(2204)
for _ in range(320):
    labels = [(random.randint(-6, 6), random.randint(-4, 4))
              for _ in range(random.randint(0, 6))]
    check(labels)
print("Verified the raw height derivatives for 321 original Artin matrices.")
