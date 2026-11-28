"""Calibrate the exact endpoint formulas on Laurent products of zero-character arcs."""

from collections import Counter
from functools import reduce
from pathlib import Path
from random import Random
from runpy import run_path

arith = run_path(str(Path(__file__).parents[1] / "modular-witnesses.py"))
matrix_mul = arith["multiply"]
identity = arith["IDENTITY"]
one, zero, t, u = (arith[name] for name in ("ONE", "ZERO", "T", "T_INV"))


def add(*terms):
    coefficients = Counter()
    for term in terms:
        coefficients.update(term)
    return {degree: value for degree, value in coefficients.items() if value}


def scale(value, terms):
    return {degree: value * c for degree, c in terms.items() if value * c}


def bar(terms):
    return {-degree: value for degree, value in terms.items()}


def mul(*terms):
    return reduce(lambda a, b: arith["dot"]((a,), (b,)), terms, one)


s = add(t, u)
p = add(s, {0: -1})
q = add(one, scale(-1, t))
swap = ((zero, one, zero), (one, zero, zero), (zero, zero, one))
T = ((one, zero, zero), (zero, p, mul(s, bar(q))), (zero, q, scale(-1, p)))


def power_a(n):
    sign = (-1) ** (n % 2)
    return (({-n: sign}, zero, zero), (zero, {n: sign}, zero), identity[2])


def arc(exponents):
    assert sum(exponents) == 0 and all(exponents[1:-1])
    factors = zip((identity,) + (T,) * (len(exponents) - 1), map(power_a, exponents))
    return reduce(matrix_mul, (m for pair in factors for m in pair), identity)


def sign(n):
    return 1 if n % 2 == 0 else -1


def bounds(exponents, matrix):
    first, last = exponents[0], exponents[-1]
    interior = exponents[1:-1]
    rises, falls = sum(max(m, 0) for m in interior), sum(min(m, 0) for m in interior)
    n_pos, n_neg = sum(m > 0 for m in interior), sum(m < 0 for m in interior)
    r = len(exponents) - 1
    high, low_abs = r - falls, r + rises
    d, c = matrix[1][1], matrix[2][1]
    assert (min(d), max(d)) == (-low_abs, high)
    assert (min(c), max(c)) == (-low_abs-first+1, high-first)
    assert d[high] == sign(n_neg - falls) and d[-low_abs] == sign(n_pos - rises)
    assert c[max(c)] == -sign(first) * d[high]
    assert c[min(c)] == sign(first) * d[-low_abs]
    return high, low_abs, n_pos, n_neg


def rotation_summary(words, matrices, summaries):
    c = [m[2][1] for m in matrices]
    d = [m[1][1] for m in matrices]
    delta = [sign(len(w) - 1) for w in words]
    g = reduce(matrix_mul, (matrix_mul(m, swap) for m in matrices), identity)
    a = mul(d[1], d[3])
    b = scale(-delta[1]*delta[2], mul(s, bar(c[1]), bar(d[2]), c[3]))
    assert g[0][0] == add(a, b)
    assert g[0][1] == scale(-delta[1], mul(s, bar(c[1]), c[2]))
    m = words[1][-1] + words[3][0]
    high, low_abs, n_pos, n_neg = summaries[2]
    assert max(b) - max(a) == low_abs - m
    assert min(a) - min(b) == high + m
    def cancels(endpoint):
        extreme = endpoint(endpoint(a), endpoint(b))
        return g[0][0].get(extreme, 0) == 0
    upper, lower = cancels(max), cancels(min)
    assert upper == (m == low_abs and n_pos % 2 == 0)
    assert lower == (m == -high and n_neg % 2 == 0)
    return upper, lower


def main():
    rng = Random(3621)
    signed = [-5, -4, -3, -2, -1, 1, 2, 3, 4, 5]
    counts = Counter()
    for i in range(360):
        words = []
        for _ in range(4):
            internal = tuple(rng.choice(signed) for _ in range(rng.randrange(6)))
            first = rng.randint(-10, 10)
            words.append((first, *internal, -first-sum(internal)))
        if i % 3:
            interior = words[2][1:-1]
            r = len(words[2])-1
            tie = r+sum(max(m, 0) for m in interior) if i % 3 == 1 else -r+sum(min(m, 0) for m in interior)
            last = tie-words[3][0]
            words[1] = (-last-sum(words[1][1:-1]), *words[1][1:-1], last)
        matrices = [arc(w) for w in words]
        summaries = [bounds(w, m) for w, m in zip(words, matrices)]
        for j in range(4):
            rotate = lambda seq: seq[j:] + seq[:j]
            upper, lower = rotation_summary(rotate(words), rotate(matrices), rotate(summaries))
            counts["rotations"] += 1
            counts["upper cancellations"] += upper
            counts["lower cancellations"] += lower
    assert counts["upper cancellations"] and counts["lower cancellations"]
    print("Verified arc endpoint formulas and four-turn cancellation tests:", dict(counts))


if __name__ == "__main__":
    main()
