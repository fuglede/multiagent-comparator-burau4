"""Compare a native bounded-width walk with exact Laurent arithmetic."""

from argparse import ArgumentParser
from collections import deque
from pathlib import Path
from runpy import run_path
from subprocess import check_output

source = run_path(str(Path(__file__).with_name("fold-projective-row.py")))
multiply, dot = source["MUL"], source["DOT"]
letters = source["LETTERS"]
canonical, reduce_word = source["canonical"], source["REDUCE"]

zero, one, t = {}, {0: 1}, {1: 1}
basis = ((one, zero, one), (zero, zero, {0: 1, 1: 1}), (zero, t, t))
swap = ((zero, one, zero), (one, zero, zero), (zero, zero, one))
p = {-1: 1, 0: -1, 1: 1}
q = {0: 1, 1: -1}
ell = {-2: -1, -1: 1, 0: -1, 1: 1}
edge = ((one, zero, zero), (zero, p, ell), (zero, q, {d: -c for d,c in p.items()}))
axis = (({-1: -1}, zero, zero), (zero, {1: -1}, zero), (zero, zero, one))
axis_inverse = (({1: -1}, zero, zero), (zero, {-1: -1}, zero), (zero, zero, one))
matrices = {1: axis, -1: axis_inverse, 2: multiply(swap, edge), -2: multiply(edge, swap)}


def normalize(row):
    origin = min(power for polynomial in row for power in polynomial)
    first = next(polynomial[min(polynomial)] for polynomial in row if polynomial)
    sign = 1 if first > 0 else -1
    return tuple(tuple(sorted((power-origin, sign*coefficient)
                              for power, coefficient in polynomial.items()))
                 for polynomial in row)


def framed_original_row(word):
    return tuple(dot(source["row"](word), column) for column in zip(*basis))


def replay(width):
    initial = normalize(framed_original_row(()))
    visited = {initial: ()}
    frontier = deque([initial])
    longest = 0
    while frontier:
        key = frontier.popleft()
        entries = tuple(dict(polynomial) for polynomial in key)
        for letter in letters:
            target = normalize(tuple(dot(entries, column) for column in zip(*matrices[letter])))
            if max(power for polynomial in target for power, _ in polynomial) > width:
                continue
            word = canonical(reduce_word(visited[key] + (letter,)))
            if target in visited:
                assert visited[target] == word
                continue
            if len(visited) < 200 or len(visited) % 10_000 == 0:
                assert target == normalize(framed_original_row(word))
            visited[target] = word
            frontier.append(target)
            longest = max(longest, len(word))
    return len(visited), longest


def check_substitution():
    braid, inverse = (-2, 3), (-3, 2)
    for letter, image in ((1, (1, -2, 1)), (-2, (1, -2))):
        before = source["BUR"](braid + source["FOLD"][letter] + inverse)
        after = source["BUR"](source["SUBSTITUTE"](image, source["FOLD"]))
        assert before == after

    numerator = ((t, t, {-1: 1, 1: 1}),
                 ({0: -1}, {2: -1}, {-1: 1, 1: 1}),
                 (one, {1: -1}, {-1: -1, 0: 1}))
    inverse_numerator = ((one, {1: -1}, {0: 1, 2: 1}),
                         (one, {-1: -1}, {-1: -1, 1: -1}),
                         (t, t, {1: 1, 2: -1}))
    for word, framed in ((braid, numerator), (inverse, inverse_numerator)):
        left = multiply(source["BUR"](word), basis)
        scaled = tuple(tuple(dot((entry,), ({0: 1, 1: 1},)) for entry in row) for row in left)
        assert scaled == multiply(basis, framed)
        assert all(-1 <= degree <= 2 for row in framed for entry in row for degree in entry)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sweep", type=Path)
    arguments = parser.parse_args()
    for letter, matrix in matrices.items():
        original = source["BUR"](source["FOLD"][letter])
        assert multiply(original, basis) == multiply(basis, matrix)
    check_substitution()
    for width in (6, 8):
        count, longest = replay(width)
        actual = check_output([arguments.sweep.resolve(), str(width), "1000000"], text=True).strip()
        expected = f"width {width} visited {count} states {count} frontier 0 longest {longest}"
        assert actual == expected, (actual, expected)
        print(actual, flush=True)
