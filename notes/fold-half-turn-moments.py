"""Check the half-turn moments using the original Artin matrices."""

from random import Random
from runpy import run_path

local = run_path("notes/fold-first-pairing-jet.py")
product, identity, add, multiply, pivot, b_power = (
    local[name] for name in ("product", "identity", "add", "multiply", "pivot", "b_power")
)


def check(labels, exponent):
    matrix = product(identity, *(pivot(h, m) for h, m in labels), b_power(exponent),
                     *(pivot(-h, -m) for h, m in labels), b_power(-exponent))
    original = add(matrix[1][0], multiply({0: -1, 1: -1}, matrix[0][0]))
    linear = sum(m * (2*h - exponent) for h, m in labels)
    cubic = sum(m * (2*h - exponent)**3 for h, m in labels)
    assert sum(c * d * (1 if d % 2 else -1) for d, c in original.items()) == -1
    assert sum(c * (d * (d - 1) // 2) * (-1 if d % 2 else 1)
               for d, c in original.items()) == cubic + 3*exponent*(exponent + 2)*linear
    return matrix, linear, cubic


assert check([(1, 2), (2, -1)], 0)[1:] == (0, -48)
matrix, linear, cubic = check([(1, 1), (-1, 1), (1, -1), (-1, -1)], 0)
assert linear == cubic == 0 and matrix != identity
random = Random(487)
for _ in range(360):
    labels = [(random.randint(-5, 5), random.randint(-4, 4))
              for _ in range(random.randint(0, 6))]
    check(labels, random.randint(-6, 6))
print("Verified 362 original Artin half-turn replays, including independent moment tests.")
