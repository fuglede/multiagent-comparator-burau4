"""Exact Laurent replay of commutators of transported outer half-twists."""

import argparse
from collections import Counter
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("single-entry-search.py")))
BUR = base["burau"]
FOLD = base["FOLD"]
TAU = base["TAU"]
INV = base["inverse"]
RED = base["reduce_word"]
SUBST = base["substitute"]
COMM = base["commutator"]
SYMBOLS = base["SYMBOLS"]
ID = base["IDENTITY"]


def pairing(w, j):
    matrix = BUR(SUBST(w, FOLD))
    result = Counter(matrix[1][j - 1])
    for degree, value in matrix[0][j - 1].items():
        result[degree] -= value
        result[degree + 1] -= value
    return {degree: value for degree, value in result.items() if value}


def candidate(w, j):
    z = RED(w + ((1,) if j == 3 else ()) + INV(SUBST(w, TAU)))
    return RED(SUBST(z, TAU) + INV(z))


def replay(data):
    counts = Counter()
    for j, w in data:
        c = candidate(w, j)
        row = pairing(w, j)
        if row:
            counts[j, "modular-only"] += 1
        elif not c:
            counts[j, "trivial"] += 1
        else:
            word = SUBST(w, FOLD)
            artin = RED(COMM((1,), word + (j,) + INV(word)))
            assert BUR(artin) == BUR(SUBST(c, FOLD)) == ID
            counts[j, "witness"] += 1
            print("WITNESS", j, w, c, artin, flush=True)
    print(dict(counts))


def read(path):
    with path.open() as stream:
        for line in stream:
            j, w = line.split()
            yield int(j), () if w == "." else tuple(SYMBOLS[i] for i in w)


def enumerate_canonical(radius):
    yield ()
    level = [(2,), (-2,)]
    for _ in range(radius):
        for w in level:
            if abs(w[-1]) == 2:
                yield w
        level = [w + (j,) for w in level for j in (1, -1, 2, -2) if j != -w[-1]]


def calibrate(data, radius):
    matches = set()
    exact_count = 0
    for w in enumerate_canonical(radius):
        for j in (1, 3):
            row = pairing(w, j)
            if not row:
                exact_count += 1
            if all(sum(value * pow(parameter, degree, modulus) for degree, value in row.items())
                   % modulus == 0 for parameter, modulus in ((3, 65521), (5, 1000000007))):
                matches.add((j, w))
    assert matches == set(data)
    print(f"Calibration matches all {len(matches)} emitted pairs and {exact_count} Laurent zeros.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("--calibrate", type=int)
    args = parser.parse_args()
    if args.calibrate is not None:
        calibrate(read(args.pairs), args.calibrate)
    replay(read(args.pairs))
