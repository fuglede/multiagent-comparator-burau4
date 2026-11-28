"""Check signed-height derivatives using the original Artin matrices."""

from functools import cache
from random import Random
from runpy import run_path

local = run_path("notes/free-group-ping-pong.py")
mat, product, monomial, add, multiply = (
    local[name] for name in ("mat", "product", "monomial", "add", "mul")
)
A, B, identity = (local[name] for name in ("a", "b", "identity"))
s3_inverse = mat((1, 0, 0), (0, 1, 0), (0, 1, monomial(-1, -1)))
A_inverse = product(local["s1"], s3_inverse)
B_inverse = product(local["s2"], A_inverse, local["s2_inv"])
assert product(A, A_inverse) == product(B, B_inverse) == identity


def powers(positive, negative):
    @cache
    def power(exponent):
        if exponent == 0:
            return identity
        if exponent > 0:
            return product(power(exponent - 1), positive)
        return product(power(exponent + 1), negative)
    return power


a_power, b_power = powers(A, A_inverse), powers(B, B_inverse)


@cache
def pivot(height, exponent):
    return product(b_power(height), a_power(exponent), b_power(-height))


def check(labels, stable_exponent):
    matrix = product(identity, *(pivot(*label) for label in labels), b_power(stable_exponent))
    pairing = add(matrix[1][0], multiply({0: -1, 1: -1}, matrix[0][0]))
    if stable_exponent == 1:
        moment = sum(4 * m * h * (1 - h * h) for h, m in labels)
    else:
        moment = sum(-4 * m * h * (h + 1) * (h + 2) for h, m in labels)

    # The original pairing is minus (1+t) times the normalized pairing.
    assert sum(c * (-1 if d % 2 else 1) for d, c in pairing.items()) == 0
    assert sum(c * d * (1 if d % 2 else -1) for d, c in pairing.items()) == 0
    assert sum(c * (d * (d - 1) // 2) * (-1 if d % 2 else 1)
               for d, c in pairing.items()) == -moment


random = Random(114)
samples = [[], [(0, 1)], [(-2, 1)], [(2, 1), (-2, 1)],
           [(1, 1), (-1, 1), (1, -1), (-1, -1)]]
for _ in range(300):
    samples.append([(random.randint(-5, 5), random.randint(-4, 4))
                    for _ in range(random.randint(0, 6))])
for labels in samples:
    for e in (-1, 1):
        check(labels, e)
print(f"Verified {2 * len(samples)} signed-height derivatives in original Artin coordinates.")
