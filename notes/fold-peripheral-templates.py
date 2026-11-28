"""Find zero Burau pairings in U L^m V L^n W for arbitrary integer m,n."""

import argparse
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from runpy import run_path

single_entry = run_path(str(Path(__file__).with_name("single-entry-search.py")))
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
MODES = (0, 0), (0, 1), (1, 0), (1, 1)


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


def terms_for(left_middle, right, single=False):
    terms = {}
    for a, b in MODES:
        first = DOT(left_middle[a], right[b][0])
        second = {} if single else DOT(left_middle[a], right[b][1])
        for degree in first.keys() | second.keys():
            terms[a, b, degree] = first.get(degree, 0), second.get(degree, 0)
    return terms


def sum_terms(terms, m, n):
    result = {}
    for (a, b, k), coefficient in terms.items():
        degree = k + 6 * (a * m + b * n)
        previous = result.get(degree, (0, 0))
        result[degree] = previous[0] + coefficient[0], previous[1] + coefficient[1]
    return {degree: coefficient for degree, coefficient in result.items() if any(coefficient)}


def normal_line(a, b, k):
    return (a, b, k) if a > 0 or (a == 0 and b > 0) else (-a, -b, -k)


def candidate_lines(terms):
    by_residue = defaultdict(list)
    by_mode = Counter((a, b, k % 6) for a, b, k in terms)
    for a, b, k in terms:
        by_residue[k % 6].append((a, b, k))
    a, b, k = min(terms, key=lambda abk: len(by_residue[abk[2] % 6]) -
                  by_mode[abk[0], abk[1], abk[2] % 6])
    return {normal_line(p - a, q - b, (k - j) // 6)
            for p, q, j in by_residue[k % 6] if (p, q) != (a, b)}


def line_parameters(line):
    p, q, k = line
    return (k, 0, q, -p) if p else (0, k, q, -p)


def solve_line(terms, line):
    m, n, r, s = line_parameters(line)
    combined = {}
    for (a, b, k), coefficient in terms.items():
        position = 6 * (a * r + b * s), k + 6 * (a * m + b * n)
        previous = combined.get(position, (0, 0))
        combined[position] = previous[0] + coefficient[0], previous[1] + coefficient[1]
    reduced = [position for position, coefficient in combined.items() if any(coefficient)]
    if not reduced:
        return None
    a, b = reduced[0]
    parameters = {(b - k) // (j - a) for j, k in reduced if j != a and (b - k) % (j - a) == 0}
    candidates = {(m + r * x, n + s * x) for x in parameters}
    return {xy for xy in candidates if not sum_terms(terms, *xy)}


def solve(terms):
    if not terms:
        return True, set(), set()
    points = set()
    lines = set()
    for line in candidate_lines(terms):
        on_line = solve_line(terms, line)
        if on_line is None:
            lines.add(line)
        else:
            points.update(on_line)
    return False, lines, {xy for xy in points if not any(a * xy[0] + b * xy[1] == k for a, b, k in lines)}


def power(word, exponent):
    return (word if exponent >= 0 else INVERSE(word)) * abs(exponent)


def at_template(u, v, w, m, n):
    return REDUCE(u + power(PERIPHERAL, m) + v + power(PERIPHERAL, n) + w)


def evaluate_pair(u, v, w, m, n, single=False):
    word = at_template(u, v, w, m, n)
    if single:
        candidate = single_entry["candidate_word"](word)
        if not candidate:
            return False
        assert row(word)[0] == {}
        artin = single_entry["check_candidate"](word, candidate)
        print("SINGLE-ENTRY WITNESS", (u, v, w), (m, n), word, candidate, artin, flush=True)
        return True
    candidate = disk_candidate(word)
    if candidate:
        expanded = SUBSTITUTE(word, FOLD)
        artin = REDUCE(COMMUTATOR(SUBDISK, expanded))
        assert row(word)[:2] == ({}, {})
        assert BUR(artin) == BUR(SUBSTITUTE(candidate, FOLD)) == ID
        print("WITNESS", (u, v, w), (m, n), word, candidate, artin, flush=True)
        return True
    return False


def prep(words):
    matrices = {word: BUR(SUBSTITUTE(word, FOLD)) for word in words}
    left = {word: tuple(MUL((matrix[2],), mode)[0] for mode in (P, Q))
            for word, matrix in matrices.items()}
    right = {word: tuple(tuple(zip(*MUL(mode, matrix)))[:2] for mode in (P, Q))
             for word, matrix in matrices.items()}
    return matrices, left, right


def calibrate():
    a, b = (1,), (2,)
    samples = [(a, b, a), (b, a, ()), ((), (), ()), (b, (), INVERSE(b)), (b, b, a)]
    matrices, left, right = prep({word for sample in samples for word in sample})
    for u, v, w in samples:
        left_middle = tuple(MUL((r,), matrices[v])[0] for r in left[u])
        terms = terms_for(left_middle, right[w])
        whole, lines, points = solve(terms)
        for m, n in product(range(-3, 4), repeat=2):
            expected = row(at_template(u, v, w, m, n))[:2]
            actual = sum_terms(terms, m, n)
            d = DOT((D,), (D,))
            expected = [{k + 4 * (m + n): c for k, c in DOT((q,), (d,)).items()} for q in expected]
            actual_coordinates = [{k: values[i] for k, values in actual.items() if values[i]}
                                  for i in range(2)]
            assert expected == actual_coordinates
            assert (not actual) == (whole or (m, n) in points or
                                    any(a * m + b * n == k for a, b, k in lines))
    print("Calibrated the Laurent expression and complete parameter solver at 245 exact matrix products.")


def search(radius, single=False):
    tile_words = list(words(radius))
    matrices, left, right = prep(tile_words)
    beginnings = [word for word in tile_words if word == canonical(word)]
    endings = [word for word in tile_words if INVERSE(word) == canonical(INVERSE(word))]
    counts = Counter()
    for u, v in product(beginnings, tile_words):
        left_middle = tuple(MUL((r,), matrices[v])[0] for r in left[u])
        for w in endings:
            counts["templates"] += 1
            terms = terms_for(left_middle, right[w], single)
            whole, lines, points = solve(terms)
            if not (whole or lines or points):
                continue
            counts["templates with solutions"] += 1
            if whole:
                counts["planes"] += 1
                candidates = list(product(range(2), repeat=2)) if single else [(0, 0), (1, 0), (0, 1)]
            else:
                counts["lines"] += len(lines)
                counts["isolated points"] += len(points)
                candidates = sorted(points)
                for line in sorted(lines):
                    m, n, r, s = line_parameters(line)
                    candidates.extend((m + r * x, n + s * x) for x in range(4 if single else 3))
            for m, n in candidates:
                counts["samples"] += 1
                assert not sum_terms(terms, m, n)
                if evaluate_pair(u, v, w, m, n, single):
                    counts["witnesses"] += 1
    print(f"Tile radius {radius}, {'one' if single else 'two'} entries: "
          f"{len(beginnings)} starts, {len(tile_words)} middle words, {len(endings)} ends.")
    counts.setdefault("witnesses", 0)
    print(dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tile-radius", type=int, default=2)
    parser.add_argument("--single-entry", action="store_true")
    args = parser.parse_args()
    if args.tile_radius < 0:
        parser.error("tile radius must be nonnegative")
    exact_checks()
    calibrate()
    search(args.tile_radius, args.single_entry)


if __name__ == "__main__":
    main()
