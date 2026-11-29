"""Replay odd reflection squares at the degenerate unitary parameter i."""

from collections import Counter
from functools import reduce
from itertools import product
from pathlib import Path
from runpy import run_path
from sys import argv


UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))
ZERO = (0, 0)
ONE = UNITS[0]
IDENTITY = (0, (0, 0), (ZERO, ZERO))
REFLECTIONS = (
    (1, (0, 0), (ZERO, ZERO)),
    (1, (1, 3), (ZERO, ZERO)),
    (0, (0, 2), (ZERO, ONE)),
)


def gaussian_sum(left, right):
    return left[0] + right[0], left[1] + right[1]


def rotate(value, turns):
    real, imaginary = value
    if turns == 0:
        return value
    if turns == 1:
        return -imaginary, real
    if turns == 2:
        return -real, -imaginary
    return imaginary, -real


def affine_product(left, right):
    swap_left, phase_left, row_left = left
    swap_right, phase_right, row_right = right
    phases = tuple((phase_left[i] + phase_right[i ^ swap_left]) % 4 for i in (0, 1))
    row = tuple(gaussian_sum(rotate(row_left[i ^ swap_right], phase_right[i ^ swap_right]),
                             row_right[i]) for i in (0, 1))
    return swap_left ^ swap_right, phases, row


def affine_word(word):
    return reduce(affine_product, (REFLECTIONS[int(color)] for color in word), IDENTITY)


def eval_i(polynomial):
    real, imaginary = 0, 0
    for power, coefficient in polynomial.items():
        a, b = UNITS[power % 4]
        real += a * coefficient
        imaginary += b * coefficient
    return real, imaginary


def scale_q(value):
    # q = 1-i.
    real, imaginary = value
    return real + imaginary, imaginary - real


def affine_matrix(state):
    swap, phases, row = state
    return (
        (ZERO if swap else UNITS[phases[0]], UNITS[phases[0]] if swap else ZERO, ZERO),
        (UNITS[phases[1]] if swap else ZERO, ZERO if swap else UNITS[phases[1]], ZERO),
        (scale_q(row[0]), scale_q(row[1]), ONE),
    )


def original_square(source, word):
    half = source["half_word"](word)
    letters = source["free_reduce"](half + tuple(-letter for letter in half))
    expanded = tuple(artin for letter in letters for artin in source["fold"][letter])
    matrix = source["burau"](expanded)
    return tuple(tuple(eval_i(entry) for entry in row) for row in matrix)


def verify(source, word):
    state = affine_word(word)
    square = affine_product(state, state)
    matrix = reduce(source["multiply"],
                    (source["generators"][int(color)] for color in word), source["identity"])
    exact = tuple(tuple(eval_i(entry) for entry in row) for row in matrix)
    assert exact == affine_matrix(state)
    assert (original_square(source, word) == affine_matrix(IDENTITY)) == (square == IDENTITY)
    assert top_from_heights(source["half_word"](word)) == state[:2]
    for cut in range(len(word) + 1):
        assert affine_product(affine_word(word[:cut]), affine_word(word[cut:])) == state
    trace = source["add"](*(matrix[i][i] for i in range(3)))
    top_involutive = square[:2] == IDENTITY[:2]
    assert top_involutive == (eval_i(trace) == ONE)
    if top_involutive:
        derivative = {power-1: power*coefficient for power, coefficient in trace.items() if power}
        assert eval_i(derivative)[0] == -sum(a*a+b*b for a,b in square[2])
    return square == IDENTITY



def top_from_heights(letters):
    exponent = height = first_moment = 0
    for letter in letters:
        if abs(letter) == 1:
            exponent += letter
            first_moment += letter * height
        else:
            height += letter // 2
    swap, phases, _ = affine_word("10" * (exponent % 4) + "02" * (height % 4) + "0")
    return swap, tuple((phase + 2 * first_moment) % 4 for phase in phases)


def load_laurent_replay():
    directory = Path(__file__).resolve().parent / "fold-odd-reflection-sweep"
    original_arguments = argv[:]
    try:
        # The existing verifier requires a native binary argument even when imported.
        argv[:] = [str(directory / "verify_sweep.py"), "."]
        return run_path(argv[0])
    finally:
        argv[:] = original_arguments


def main():
    source = load_laurent_replay()
    distribution = Counter()
    for length in (3, 5, 7, 9, 11):
        for tail in product("012", repeat=length-1):
            word = "0" + "".join(tail)
            if word[-1] != "0" and all(a != b for a, b in zip(word, word[1:])):
                distribution[verify(source, word)] += 1
    print(f"Checked {distribution.total()} cyclically reduced reflection products, "
          "their split affine products, and their original Artin squares. "
          f"At i, {distribution[True]} of the squares equal identity.")

    fixtures = (
        ("010201021020201212020121012012121020212", False, (-64, 32)),
        ("021212021021212012120101020202012010121", False, (-32, 16)),
        ("010101012", True, (0, -8)),
    )
    for word, identity_at_i, expected_derivative in fixtures:
        assert verify(source, word) == identity_at_i
        trace = source["laurent_trace"](word)
        derivative = {d-1: c*d for d,c in trace.items() if d}
        assert eval_i(trace) == ONE
        assert eval_i(derivative) == expected_derivative
    print("Checked the three trace-derivative fixtures over the Gaussian integers.")


if __name__ == "__main__":
    main()
