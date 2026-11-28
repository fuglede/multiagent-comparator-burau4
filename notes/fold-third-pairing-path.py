"""Check actual Laurent paths where last-turn screening tests are inconclusive."""

from runpy import run_path

arithmetic = run_path("notes/fold-hnn-orbit.py")
mat, product, add, mul = (arithmetic[name] for name in ("mat", "product", "add", "multiply"))
s = arithmetic["parameter_sum"]
identity = mat((1, 0, 0), (0, 1, 0), (0, 0, 1))
swap = mat((0, 1, 0), (1, 0, 0), (0, 0, 1))
a = mat(({-1: -1}, 0, 0), (0, {1: -1}, 0), (0, 0, 1))
ai = mat(({1: -1}, 0, 0), (0, {-1: -1}, 0), (0, 0, 1))
b = arithmetic["b_integral"]
edge = product(swap, b)
bi = product(edge, swap)
assert product(b, bi) == product(bi, b) == identity
c, ci = product(bi, a, b), product(bi, ai, b)
assert product(c, ci) == product(ci, c) == identity

stable = {1: b, -1: bi}
frame = {1: identity, -1: product(bi, swap)}
inverse = {1: identity, -1: product(swap, b)}
vertex = {"a": a, "A": ai, "c": c, "C": ci}


def last_turn(signs, labels):
    transport = stable[signs[0]]
    edge_frame = frame[signs[0]]
    for old, new, label in zip(signs[:-1], signs[1:], labels, strict=True):
        if old != new:
            forbidden = "cC" if old == 1 else "aA"
            assert label and any(letter not in forbidden for letter in label)
        pivot = product(identity, *(vertex[letter] for letter in label))
        change = product(inverse[old], stable[old], pivot, frame[new])
        assert not change[1][1]
        x, _, weighted_z = edge_frame[0]
        d, _, q = (row[1] for row in change)
        terms = mul(d, x), mul(q, weighted_z)
        edge_frame = product(edge_frame, change)
        transport = product(transport, pivot, stable[new])
        assert add(*terms) == edge_frame[0][1] == transport[0][0]
    return d, q, x, weighted_z, terms


def quotient(numerator, denominator):
    """Return the exact Laurent quotient or raise on a nonzero remainder."""
    work, result = numerator.copy(), {}
    if not work:
        return result
    bottom, high = min(work), max(denominator)
    while work:
        degree = max(work)
        assert degree - bottom >= high - min(denominator)
        coefficient, rest = divmod(work[degree], denominator[high])
        assert rest == 0
        factor = {degree - high: coefficient}
        result.update(factor)
        work = add(work, {k: -v for k, v in mul(denominator, factor).items()})
    return result


signs, labels = (-1, -1, -1, 1, 1, 1, 1), ("", "", "C", "", "c", "")
_, _, _, _, (a_term, b_term) = last_turn(signs, labels)
assert (min(a_term), max(a_term)) == (min(b_term), max(b_term)) == (-5, 8)
assert (a_term[-5], a_term[8], b_term[-5], b_term[8]) == (-1, -1, 1, 1)
remaining = add(a_term, b_term)
assert (min(remaining), max(remaining), len(remaining)) == (-4, 7, 12)

signs, labels = (1, -1, 1, -1, 1), ("AA", "CC", "AA", "cc")
d, q, x, weighted_z, terms = last_turn(signs, labels)
assert quotient(x, {k: -v for k, v in mul(s, q).items()}) != quotient(quotient(weighted_z, s), d)
assert add(*terms)

print("Checked two-ended cancellation and unequal last-turn quotients on actual reduced paths.")
