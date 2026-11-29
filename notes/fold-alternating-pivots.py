"""Verify the Laurent expansion for alternating complementary powers."""

from itertools import product as tuples
from random import Random
from runpy import run_path

arithmetic = run_path("notes/free-group-ping-pong.py")
mat, product, monomial, add, mul = (
    arithmetic[name] for name in ("mat", "product", "monomial", "add", "mul")
)
identity = arithmetic["identity"]
p, q, ell = {-1: 1, 0: -1, 1: 1}, {0: 1, 1: -1}, {1: 1, 0: -1, -2: -1, -1: 1}
E = mat((1, 0, 0), (0, p, ell), (0, q, {k: -v for k, v in p.items()}))
S = mat((0, 1, 0), (1, 0, 0), (0, 0, 1))
B, B_inverse = product(S, E), product(E, S)
assert product(E, E) == identity


def phase(exponent):
    return monomial(exponent, -1 if exponent % 2 else 1)


def diagonal_power(exponent):
    return mat((phase(-exponent), 0, 0), (0, phase(exponent), 0), (0, 0, 1))


def matrices(powers):
    for i, u in enumerate(powers):
        if i % 2:
            yield product(B_inverse, diagonal_power(u), B)
        else:
            yield product(B, diagonal_power(-u), B_inverse)


def subset_terms(powers, factors):
    # The endpoints use their active axes. Each outer factor is separated
    # from the next by at least one active factor.
    n = len(powers)
    for mask in range(1 << (n - 2)):
        if mask & (mask << 1):
            continue
        outer = mask << 1
        term = monomial(0)
        for i, (u, factor) in enumerate(zip(powers, factors)):
            axis = i % 2
            if outer & (1 << i):
                entry = phase(u)
            else:
                left_axis = i == 0 or outer & (1 << (i - 1))
                right_axis = i == n - 1 or outer & (1 << (i + 1))
                entry = factor[axis if left_axis else 2][axis if right_axis else 2]
            term = mul(term, entry)
        yield term


def maximum_weight(powers):
    # Keep the largest weight and the signed number of subsets attaining it.
    previous_off = (0, 1)
    previous_on = None

    def combine(left, right):
        if right is None or left[0] > right[0]:
            return left
        if right[0] > left[0]:
            return right
        return left[0], left[1] + right[1]

    for u in powers[1:-1]:
        next_off = combine(previous_off, previous_on)
        previous_on = (previous_off[0] + u - 2, -previous_off[1]) if u >= 2 else None
        previous_off = next_off
    return combine(previous_off, previous_on)


def upper_term(powers):
    weight, count = maximum_weight(powers)
    degree = sum(2 + max(-u, 0) for u in powers) + weight
    # One minus for each active n-row, with the parity unchanged by outer
    # factors. Then include the scalar leading signs of the active factors.
    sign = (-1) ** (len(powers) - 1 + sum((u if u < 0 else 1) % 2 for u in powers))
    return degree, sign * (-1) ** (weight % 2) * count


def ordered_moment(powers):
    return sum(powers[i] * powers[j] for i in range(0, len(powers), 2)
               for j in range(i + 1, len(powers), 2))


def check(powers):
    factors = tuple(matrices(powers))
    pairing = product(*factors)[0][1]
    assert add(*subset_terms(powers, factors)) == pairing
    high, high_coefficient = upper_term(powers)
    reflected_high, reflected_coefficient = upper_term(tuple(-u for u in powers))
    assert all(-reflected_high <= k <= high for k in pairing)
    assert pairing.get(high, 0) == high_coefficient
    assert pairing.get(-reflected_high, 0) == reflected_coefficient
    # The quadratic coefficient at -1 is unchanged under t=-exp(x)
    # because the constant and first-order coefficients vanish.
    assert sum(c * (-1 if d % 2 else 1) for d, c in pairing.items()) == 0
    assert sum(c * d * (1 if d % 2 else -1) for d, c in pairing.items()) == 0
    assert sum(c * (d * (d - 1) // 2) * (-1 if d % 2 else 1)
               for d, c in pairing.items()) == -72 * ordered_moment(powers)
    return pairing


fixture = (1, 2, -2, 2, 1, 1)
assert not upper_term(fixture)[1] and not upper_term(tuple(-u for u in fixture))[1]
assert ordered_moment(fixture) == 0
pairing = check(fixture)
assert pairing
print("Both leading bounds and the quadratic coefficient vanish in the fixture.")
print("Actual Laurent support:", (min(pairing), max(pairing)), "with", len(pairing), "terms.")

random = Random(716)
values = (-3, -2, -1, 1, 2, 3)
cases = list(tuples((-2, -1, 1, 2), repeat=4))
cases.extend(tuple(random.choice(values) for _ in range(n)) for n in (2, 4, 6, 8, 10)
             for _ in range(48))
for powers in cases:
    check(powers)
print(f"Verified the subset expansion, both leading terms, and the quadratic coefficient on {len(cases)} paths.")
