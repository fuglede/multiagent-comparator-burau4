"""Check projective Burau row collisions with exact Laurent arithmetic."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("single-entry-search.py")))
arithmetic = base["arithmetic"]
BUR = arithmetic["burau"]
DOT = arithmetic["dot"]
ID = arithmetic["IDENTITY"]
COMMUTATOR = arithmetic["commutator"]
MUL = arithmetic["multiply"]
REDUCE = base["reduce_word"]
INVERSE = base["inverse"]
SUBSTITUTE = base["substitute"]
ACTION = base["action"]
FOLD = base["FOLD"]
SUBDISK = base["SUBDISK"]
PERIPHERAL = base["PERIPHERAL"]
SYMBOLS = base["SYMBOLS"]
SPELL = {value: letter for letter, value in SYMBOLS.items()}
LETTERS = 1, -1, 2, -2
POINTS = 3, 5
MODULI = 65521, 1000000007


def canonical(word):
    while True:
        if word[:2] == PERIPHERAL[:2]:
            word = REDUCE(INVERSE(PERIPHERAL) + word)
        elif word[:3] == INVERSE(PERIPHERAL)[:3]:
            word = REDUCE(PERIPHERAL + word)
        else:
            return word


def words(radius):
    frontier = [()]
    for length in range(radius + 1):
        yield from frontier
        if length < radius:
            frontier = [word + (letter,) for word in frontier for letter in LETTERS
                        if not word or letter != -word[-1]]


def row(word):
    return BUR(SUBSTITUTE(word, FOLD))[2]


def reduced_name(word):
    return "".join(map(SPELL.get, word)) or "."


def projective_key(entries, point, modulus):
    values = [sum(c * pow(point, exponent, modulus) for exponent, c in poly.items()) % modulus
              for poly in entries]
    leading = next(value for value in values if value)
    reciprocal = pow(leading, -1, modulus)
    return tuple(value * reciprocal % modulus for value in values)


def exactly_projective(left, right):
    return all(DOT((left[i],), (right[j],)) == DOT((left[j],), (right[i],))
               for i, j in combinations(range(3), 2))


def free_candidate(word):
    return REDUCE(ACTION(word, 3) + INVERSE(word))


def check_pair(left, right):
    word = REDUCE(left + INVERSE(right))
    candidate = free_candidate(word)
    if not exactly_projective(row(left), row(right)):
        return "nonzero"
    expanded = SUBSTITUTE(word, FOLD)
    assert BUR(expanded)[2][:2] == ({}, {})
    artin_candidate = REDUCE(COMMUTATOR(SUBDISK, expanded))
    assert BUR(artin_candidate) == BUR(SUBSTITUTE(candidate, FOLD)) == ID
    if candidate:
        print("WITNESS", reduced_name(left), reduced_name(right), word, candidate, artin_candidate)
        return "witness"
    return "trivial"


def read_pairs(path):
    with path.open() as source:
        for line in source:
            left, right = line.split()
            yield tuple(() if word == "." else tuple(SYMBOLS[letter] for letter in word)
                        for word in (left, right))


def replay(path, expected):
    counts = Counter(check_pair(left, right) for left, right in read_pairs(path))
    assert sum(counts.values()) == expected
    print("Exact survivor statuses", dict(counts))


def calibrate(path, radius, expected):
    first = defaultdict(list)
    second = defaultdict(list)
    for word in words(radius):
        entries = row(word)
        keys = tuple(projective_key(entries, point, modulus) for point, modulus in zip(POINTS, MODULI))
        first[keys[0]].append(word)
        second[keys].append(word)
        reduced = canonical(word)
        assert len(reduced) <= len(word)
        assert not free_candidate(REDUCE(word + INVERSE(reduced)))
        assert exactly_projective(entries, row(reduced))
    first_count = sum(len(bucket) * (len(bucket) - 1) // 2 for bucket in first.values())
    pairs = {frozenset(pair) for bucket in second.values() for pair in combinations(bucket, 2)}
    assert pairs == {frozenset(pair) for pair in read_pairs(path)}
    assert sum(len(bucket) for bucket in first.values()) == 2 * 3**radius - 1
    for left, right in pairs:
        assert canonical(left) == canonical(right)
        assert check_pair(left, right) == "trivial"
    assert len(pairs) == expected
    assert len({canonical(word) for word in words(radius)}) == sum(word == canonical(word) for word in words(radius))
    print(f"Calibrated {first_count} first-modulus and {len(pairs)} two-modulus pairs, all exact and trivial.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("--expected", type=int, required=True)
    parser.add_argument("--calibrate", type=int)
    args = parser.parse_args()
    assert row(PERIPHERAL) == ({}, {}, {-4: 1})
    base["algebra_checks"]()
    if args.calibrate is None:
        replay(args.pairs, args.expected)
    else:
        calibrate(args.pairs, args.calibrate, args.expected)


if __name__ == "__main__":
    main()
