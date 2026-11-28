"""Exact folding matrices and peripheral projector identities."""

from pathlib import Path
from runpy import run_path

single_entry = run_path(str(Path(__file__).resolve().parents[1] / "single-entry-search.py"))
BUR, MUL, REDUCE, INVERSE, SUBSTITUTE, FOLD, SUBDISK, PERIPHERAL, COMMUTATOR, ID = (
    single_entry[name] for name in ("burau", "multiply", "reduce_word", "inverse", "substitute",
                                    "FOLD", "SUBDISK", "PERIPHERAL", "commutator", "IDENTITY")
)
DOT = single_entry["arithmetic"]["dot"]
LETTERS = (1, -1, 2, -2)
PERIPHERAL_INVERSE = INVERSE(PERIPHERAL)


def words(radius):
    frontier = [()]
    for depth in range(radius + 1):
        yield from frontier
        if depth < radius:
            frontier = [word + (letter,) for word in frontier for letter in LETTERS
                        if not word or letter != -word[-1]]


def canonical(word):
    while True:
        if word[:2] == PERIPHERAL[:2]:
            word = REDUCE(PERIPHERAL_INVERSE + word)
        elif word[:3] == PERIPHERAL_INVERSE[:3]:
            word = REDUCE(PERIPHERAL + word)
        else:
            return word


def row(word):
    return BUR(SUBSTITUTE(word, FOLD))[2]


def disk_candidate(word):
    return REDUCE(single_entry["action"](word, 3) + INVERSE(word))

D = {0: 1, 1: 1, 2: 1}
P = (({}, {}, {0: 1}), ({}, {}, {0: 1, 1: 1}), ({}, {}, D))


def add(left, right, factor=1):
    result = dict(left)
    for degree, coefficient in right.items():
        result[degree] = result.get(degree, 0) + factor * coefficient
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


Q = tuple(tuple(add(D if i == j else {}, P[i][j], -1) for j in range(3)) for i in range(3))


def matrix_shift(matrix, power):
    return tuple(tuple({k + power: c for k, c in poly.items()} for poly in line) for line in matrix)


def exact_checks():
    diagonal = tuple(tuple(D if i == j else {} for j in range(3)) for i in range(3))
    zero = (({}, {}, {}),) * 3
    assert MUL(P, Q) == MUL(Q, P) == zero
    assert MUL(P, P) == MUL(diagonal, P)
    assert MUL(Q, Q) == MUL(diagonal, Q)
    l = BUR(SUBSTITUTE(PERIPHERAL, FOLD))
    left = MUL(diagonal, l)
    p = matrix_shift(P, -4)
    q = matrix_shift(Q, 2)
    right = tuple(tuple(add(p[i][j], q[i][j]) for j in range(3)) for i in range(3))
    assert left == right
    assert SUBSTITUTE(PERIPHERAL, single_entry["TAU"]) == PERIPHERAL


def power(word, exponent):
    return (word if exponent >= 0 else INVERSE(word)) * abs(exponent)
