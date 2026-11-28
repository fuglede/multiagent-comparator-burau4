"""Verify the modular survivors from single-entry-search.cpp."""

import argparse
from collections import Counter
from math import comb
from pathlib import Path
from runpy import run_path

arithmetic = run_path(str(Path(__file__).with_name("modular-witnesses.py")))
burau = arithmetic["burau"]
commutator = arithmetic["commutator"]
inverse = arithmetic["inverse"]
multiply = arithmetic["multiply"]
reduce_word = arithmetic["reduce_word"]
IDENTITY = arithmetic["IDENTITY"]
GENERATORS = arithmetic["GENERATORS"]

MODULUS = 1_000_000_007
FOLD = {1: (3, -1), 2: (2, 3, -1, -2)}
TAU = {1: (1,), 2: (-1, 2)}
PAIR_ACTION = {1: (2,), 2: (-1, 2)}
for table in (FOLD, TAU, PAIR_ACTION):
    table.update({-letter: inverse(word) for letter, word in tuple(table.items())})
FOLD_MATRIX = {letter: burau(artin) for letter, artin in FOLD.items()}
SUBDISK = (2, 1) * 3
PERIPHERAL = (-2, 1, 2, -1)
SYMBOLS = {"a": 1, "A": -1, "b": 2, "B": -2}


def substitute(word, images):
    return reduce_word(letter for name in word for letter in images[name])


def action(word, power):
    for _ in range(power):
        word = substitute(word, PAIR_ACTION)
    return word


def candidate_word(word):
    discrepancy = reduce_word(word + inverse(substitute(word, TAU)))
    return reduce_word(action(discrepancy, 3) + inverse(discrepancy))


def fixed_by_shear(word):
    signs = [letter for letter in word if abs(letter) == 2]
    return len(signs) % 2 == 0 and all(
        letter == (-2 if index % 2 == 0 else 2) for index, letter in enumerate(signs)
    )


def expected_trivial_counts(radius, quotient):
    canonical = [1] + [0] * radius
    for length in range(1, radius + 1):
        for b_letters in range(2, length + 1, 2):
            gaps = b_letters - 1
            for lead_length in range(length - b_letters - gaps + 1):
                gap_length = length - b_letters - lead_length
                leading_signs = 2 if lead_length else 1
                canonical[length] += leading_signs * 2**gaps * comb(gap_length - 1, gaps - 1)
    if quotient:
        return canonical
    return [canonical[length] + 2 * sum(canonical[:length]) for length in range(radius + 1)]


def algebra_checks():
    e1 = ({0: 1}, {}, {})
    assert tuple(row[1] for row in multiply(GENERATORS[2], GENERATORS[1])) == e1
    one, zero, t = {0: 1}, {}, {1: 1}
    negative_sum = {0: -1, 1: -1}
    form = ((negative_sum, one, zero), (t, negative_sum, one), (zero, t, negative_sum))
    start = ((one,), ({0: 1, 1: 1},), ({0: 1, 1: 1, 2: 1},))
    assert multiply(form, start) == ((zero,), (zero,), ({0: -1, 1: -1, 2: -1, 3: -1},))
    assert burau(SUBDISK) == (({3: 1}, zero, {0: 1, 1: -1}),
                            (zero, {3: 1}, {0: 1, 2: -1}), (zero, zero, one))
    for letter in (1, 2, 3):
        generator = GENERATORS[letter]
        adjoint = tuple(tuple({-j: c for j, c in entry.items()} for entry in column)
                        for column in zip(*generator))
        assert multiply(multiply(adjoint, form), generator) == form
    assert action(PERIPHERAL, 3) == PERIPHERAL
    for letter in (1, 2):
        assert action((letter,), 6) == reduce_word(PERIPHERAL + (letter,) + inverse(PERIPHERAL))


def exact_entry(word):
    row = (IDENTITY[2],)
    for letter in word:
        row = multiply(row, FOLD_MATRIX[letter])
    return row[0][0]


def check_candidate(word, candidate):
    expanded = substitute(word, FOLD)
    conjugate = expanded + (1,) + inverse(expanded)
    artin = reduce_word(commutator(SUBDISK, conjugate))
    assert burau(artin) == IDENTITY
    assert burau(substitute(candidate, FOLD)) == IDENTITY
    return artin


def read_counts(path, quotient):
    counts = {}
    with path.open() as stream:
        for line in stream:
            depth, words, zeros = map(int, line.split())
            expected = (2 if quotient else 4) * 3**(depth - 1) if depth else 1
            assert depth == len(counts) and words == expected and 0 <= zeros <= words
            counts[depth] = (words, zeros)
    assert counts
    return counts


def verify(survivor_path, counts, quotient):
    point = 3 if quotient else 2
    radius = max(counts)
    survivor_counts = Counter()
    trivial_counts = Counter()
    rational_zeros = Counter()
    prime_only_zeros = Counter()
    exact_zeros = Counter()
    with survivor_path.open() as stream:
        for line in stream:
            name = line.strip()
            word = () if name == "." else tuple(SYMBOLS[letter] for letter in name)
            length = len(word)
            assert reduce_word(word) == word and length <= radius
            assert not (quotient and word and abs(word[-1]) != 2)
            survivor_counts[length] += 1
            candidate = candidate_word(word)
            assert (not candidate) == fixed_by_shear(word)
            if not candidate:
                trivial_counts[length] += 1
                continue
            polynomial = exact_entry(word)
            residue = sum(coefficient * pow(point, degree, MODULUS)
                          for degree, coefficient in polynomial.items()) % MODULUS
            assert residue == 0
            if not polynomial:
                artin = check_candidate(word, candidate)
                exact_zeros[length] += 1
                print(f"WITNESS {name} {candidate=} {artin=}", flush=True)
                continue
            least = min(polynomial)
            value = sum(coefficient * point**(degree - least)
                        for degree, coefficient in polynomial.items())
            if value == 0:
                rational_zeros[length] += 1
            else:
                prime_only_zeros[length] += 1
    expected = expected_trivial_counts(radius, quotient)
    print("depth visited modular_zero trivial_braid rational_only prime_only exact_witness")
    for length, (visited, sieve_zeros) in counts.items():
        assert survivor_counts[length] == sieve_zeros
        assert trivial_counts[length] == expected[length]
        print(length, visited, sieve_zeros, trivial_counts[length], rational_zeros[length],
              prime_only_zeros[length], exact_zeros[length])
    print("total", sum(visited for visited, _ in counts.values()), sum(survivor_counts.values()),
          sum(trivial_counts.values()), sum(rational_zeros.values()), sum(prime_only_zeros.values()),
          sum(exact_zeros.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("survivors", type=Path)
    parser.add_argument("counts", type=Path)
    parser.add_argument("--quotient", action="store_true")
    args = parser.parse_args()
    algebra_checks()
    verify(args.survivors, read_counts(args.counts, args.quotient), args.quotient)


if __name__ == "__main__":
    main()
