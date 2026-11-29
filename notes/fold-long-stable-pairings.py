"""Check the outer-pairing spectral overlap bound at both Laurent ends."""

from functools import cache, reduce
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

local = Path(__file__).resolve().parent
arithmetic = run_path(str(local / "fold-two-pivot-pairing.py"))
multiply, identity, dot = (arithmetic[k] for k in ("MUL", "identity", "DOT"))
stable_power = arithmetic["stable_power"]
arithmetic["calibrate_projectors"]()
projectors = dict(arithmetic["projectors"])
signed_exponents = (1, 0, -1)
outer = run_path(str(local / "fold-outer-pairing-hnn.py"))
stable_length, pairing = outer["stable_length"], outer["pairing"]


def pivot(m):
    sign = (-1) ** (m % 2)
    return (({-m: sign}, {}, {}), ({}, {m: sign}, {}), ({}, {}, {0: 1}))


@cache
def overlap(left, right, m):
    return multiply(multiply(projectors[left], pivot(m)), projectors[right])[0][0]


def extremes(poly, direction):
    degree = max(poly, key=lambda j: direction * j)
    return direction * degree, poly[degree]


@cache
def edge(left, right, m, direction):
    poly = overlap(left, right, m)
    return extremes(poly, direction) if poly else None


def spectral_bound(runs, pivots, direction):
    """Compute the potential degree and its exact signed coefficient."""
    states = {s: (direction * s * runs[0], (-1) ** ((s * runs[0]) % 2))
              for s in signed_exponents}
    for step, (m, n) in enumerate(zip(pivots, runs[1:])):
        following = {}
        for right in signed_exponents:
            for left, (degree, leading) in states.items():
                change = edge(left, right, m, direction)
                if change is None:
                    continue
                score = degree + change[0] + direction * right * n
                if step and left == 0:
                    score -= 1
                coefficient = leading * change[1] * (-1) ** ((right * n) % 2)
                stored = following.get(right)
                if stored is None or score > stored[0]:
                    following[right] = (score, coefficient)
                elif score == stored[0]:
                    following[right] = (score, stored[1] + coefficient)
        states = following
    degree = max(score for score, _ in states.values())
    return degree, sum(c for score, c in states.values() if score == degree)


def exact(runs, pivots):
    factors = [stable_power(runs[0])]
    for m, n in zip(pivots, runs[1:]):
        factors.extend((pivot(m), stable_power(n)))
    return reduce(multiply, factors, identity)[0][0]


bad = {(1, 1, -1), (1, 1, 1), (-1, -1, -1), (-1, -1, 1),
       (1, -1, -2), (-1, 1, 2)}
for projection in projectors.values():
    # Each entry times the first diagonal entry is a single row-column product.
    for i, j in product(range(3), repeat=2):
        assert dot((projection[i][j],), (projection[0][0],)) == \
            dot((projection[i][0],), (projection[0][j],))

for s, t in product((1, -1), repeat=2):
    for m in (-3, -2, -1, 1, 2, 3):
        polynomial = overlap(s, t, m)
        possible = [max(projectors[s][0][j]) + max(projectors[t][j][0]) + a * m
                    for j, a in enumerate((-1, 1, 0))]
        if abs(m) == 3:
            assert possible[1 if m > 0 else 0] > max(
                score for j, score in enumerate(possible) if j != (1 if m > 0 else 0))
        if (s, t, m) in bad:
            assert not polynomial
        else:
            assert polynomial and max(polynomial) == max(possible)

for s, i, j in product((1, -1), range(3), range(3)):
    fixed = max(projectors[s][i][j])
    assert 3 + fixed > max(projectors[0][i][j])
    assert 6 + fixed > max(projectors[-s][i][j])


def opposite_sign(n):
    return 1 if n > 0 else -1


def expand(runs, pivots):
    word = []
    for n, m in zip(runs, pivots + (0,)):
        word.extend([2 * opposite_sign(n)] * abs(n))
        word.extend([opposite_sign(m)] * abs(m))
    return tuple(word)


def check_artin(runs, pivots, value):
    denominator = arithmetic["denominator"]
    scale = reduce(lambda a, b: dot((a,), (b,)), (denominator for _ in runs), {0: 1})
    original = pairing(expand(runs, pivots), 1)
    assert dot((original,), (scale,)) == dot((value,), ({0: -1, 1: -1},))


def check_family(runs, pivots):
    assert min(map(abs, runs)) >= 3
    signs = tuple(map(opposite_sign, runs))
    assert all((s, t, m) not in bad for s, t, m in zip(signs, signs[1:], pivots))
    value = exact(runs, pivots)
    predicted = spectral_bound(runs, pivots, 1)
    assert value and predicted == extremes(value, 1)


random = Random(48138)
good_checks = 0
for count in range(1, 7):
    for sample in range(25):
        runs = tuple(random.choice((-6, -5, -4, -3, 3, 4, 5, 6)) for _ in range(count+1))
        signs = tuple(map(opposite_sign, runs))
        pivots = tuple(random.choice([m for m in range(-5, 6) if m and (s, t, m) not in bad])
                       for s, t in zip(signs, signs[1:]))
        check_family(runs, pivots)
        if sample < 4:
            check_artin(runs, pivots, exact(runs, pivots))
        good_checks += 1

for _ in range(180):
    count = random.randint(1, 6)
    runs = tuple(random.choice((-4, -3, -2, -1, 1, 2, 3, 4)) for _ in range(count+1))
    pivots = tuple(random.choice((-3, -2, -1, 1, 2, 3)) for _ in range(count))
    value = exact(runs, pivots)
    for direction in (1, -1):
        bound, leading = spectral_bound(runs, pivots, direction)
        assert not value or extremes(value, direction)[0] <= bound
        assert value.get(direction * bound, 0) == leading

print(f"Checked {good_checks} long-run exclusions and 180 two-sided spectral bounds.")

runs, pivots = (-3, 2, 1, 1), (-2, -2, -1)
assert sum(runs) == 1 and stable_length(expand(runs, pivots)) == 5
assert all(spectral_bound(runs, pivots, direction)[1] == 0 for direction in (1, -1))
value = exact(runs, pivots)
assert len(value) == 21
check_artin(runs, pivots, value)
print("Replayed 25 original Artin pairings, including a five-edge cancellation at both bounds.")
