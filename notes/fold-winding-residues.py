"""Check winding residue tests in the original Artin representation."""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

arithmetic = run_path(str(Path(__file__).with_name("fold-outer-pairing.py")))
burau = arithmetic["BUR"]
fold = arithmetic["FOLD"]
substitute = arithmetic["SUBST"]
inverse = arithmetic["INV"]
commutator = arithmetic["COMM"]
reduce_word = arithmetic["RED"]
identity = arithmetic["ID"]

SIXTH_POWERS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def path_edges(word):
    x = y = 0
    horizontal, vertical = Counter(), Counter()
    for letter in word:
        sign = 1 if letter > 0 else -1
        if abs(letter) == 1:
            horizontal[x - (sign < 0), y] += sign
            x += sign
        else:
            vertical[x, y - (sign < 0)] += sign
            y += sign
    return horizontal, vertical, (x, y)


def winding(word):
    horizontal, vertical, endpoint = path_edges(word)
    assert endpoint == (0, 0)
    if not any(horizontal.values()):
        assert not any(vertical.values())
        return {}
    columns = {x for x, _ in horizontal}
    rows = [y for _, y in horizontal]
    cells = {}
    for x in columns:
        index = 0
        for y in range(min(rows), max(rows)+1):
            index += horizontal[x, y]
            if index:
                cells[x, y] = index
        assert index == 0
    boundary = Counter()
    for (x, y), count in cells.items():
        boundary[x+1, y] += count
        boundary[x, y] -= count
    assert boundary == vertical
    return cells


def residue_totals(cells, modulus):
    totals = Counter()
    for (x, y), count in cells.items():
        totals[x % modulus, y % modulus] += count
    return tuple(totals[q] for q in product(range(modulus), repeat=2))


def derivative_zero(matrix, powers):
    return all(sum(c*d*powers[d % len(powers)][i] for d, c in entry.items()) == 0
               for row in matrix for entry in row for i in range(2))


def check_derivatives(word):
    cells = winding(word)
    actual = burau(substitute(word, fold))
    for modulus, powers in [(2, ((1, 0),)), (3, SIXTH_POWERS)]:
        equal = len(set(residue_totals(cells, modulus))) == 1
        assert derivative_zero(actual, powers) == equal, (word, modulus, cells)
    return actual


def mixed_moments(word):
    horizontal, _, endpoint = path_edges(word)
    assert endpoint == (0, 0)
    return tuple(sum(m*x**i*y**j for (x, y), m in horizontal.items())
                 for i in range(4) for j in range(4-i))


def check_shears(word):
    cells = winding(word)
    horizontal, _, endpoint = path_edges(word)
    assert endpoint == (0, 0)
    for s in (-2, -1, 0, 1, 2):
        substitutions = {1: (1,) + ((2 if s > 0 else -2),)*abs(s), 2: (2,)}
        substitutions.update({-key: inverse(value) for key, value in tuple(substitutions.items())})
        sheared = substitute(word, substitutions)
        cumulants, _, endpoint = path_edges(sheared)
        assert endpoint == (0, 0)
        for degree in range(4):
            from_word = sum(m*y**degree for (_, y), m in cumulants.items())
            from_edges = sum(m*(y+s*x)**degree for (x,y), m in horizontal.items())
            from_cells = sum(m*((y+s*x)**degree - (y+1+s*x)**degree)
                             for (x,y), m in cells.items())
            assert from_word == from_edges == from_cells


def closed_path(prefix):
    _, _, (x, y) = path_edges(prefix)
    horizontal = (-1 if x > 0 else 1,)*abs(x)
    vertical = (-2 if y > 0 else 2,)*abs(y)
    return reduce_word(prefix + horizontal + vertical)


if __name__ == "__main__":
    a, b = (1,), (2,)
    c = commutator(a, b)
    fixtures = [
        commutator(a*2, b*2),
        commutator(a*3, b*3),
        commutator(c, a*2),
        commutator(c, a*3),
        commutator(c, a*6),
    ]
    sample = commutator(c, a*6)
    assert all(not any(residue_totals(winding(sample), m)) for m in (2, 3))
    assert check_derivatives(sample) != identity
    assert any(mixed_moments(sample))
    rng = Random(9007)
    for _ in range(210):
        fixtures.append(closed_path(tuple(rng.choice((1,-1,2,-2))
                                          for _ in range(rng.randint(2, 18)))))
    for word in fixtures:
        check_derivatives(word)
        check_shears(word)
    for first, second in product((a, b), repeat=2):
        weight_four = commutator(commutator(c, first), second)
        for third in (a, b):
            assert not any(mixed_moments(commutator(weight_four, third)))
    print(f"Checked both roots and five height shears on {len(fixtures)} original folding words.")
