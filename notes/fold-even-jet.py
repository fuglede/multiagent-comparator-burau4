"""Replay the joint specialization filter using exact Laurent arithmetic."""

from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path

arithmetic = run_path(str(Path(__file__).with_name("modular-witnesses.py")))
burau = arithmetic["burau"]
commutator = arithmetic["commutator"]
inverse = arithmetic["inverse"]

A = (3, -1)
B = (2, *A, -2)
LETTERS = {"a": A, "b": B, "A": inverse(A), "B": inverse(B)}
WITNESSES = ("aa", "baBA", "bb", "abaB", "abbA")
IDENTITY = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))


def folding_matrix(word):
    return burau(tuple(letter for name in word for letter in LETTERS[name]))


def evaluate(matrix, point, derivative=False):
    # The sign of (-1)^k depends on parity, including for negative k.
    def entry(polynomial):
        factor = point if derivative else 1
        return sum(
            coefficient * (k * factor if derivative else 1) * (point if k % 2 else 1)
            for k, coefficient in polynomial.items()
        )

    return tuple(tuple(map(entry, row)) for row in matrix)


def determinant(rows):
    def signed_term(permutation):
        inversions = sum(
            permutation[i] > permutation[j] for i in range(len(rows)) for j in range(i + 1, len(rows))
        )
        return (-1) ** inversions * prod(row[j] for row, j in zip(rows, permutation))

    return sum(map(signed_term, permutations(range(len(rows)))))


def negative_sum(left, right):
    return tuple(tuple(-a - b for a, b in zip(row, other)) for row, other in zip(left, right))


def main():
    for generator, m, n in (("a", 1, 0), ("b", 0, 1)):
        assert evaluate(folding_matrix(generator), -1) == (
            (1 - n, -m - n, n), (0, 1, 0), (-n, -m - n, 1 + n)
        )

    exponents = []
    tangents = []
    for word in WITNESSES:
        matrix = folding_matrix(word)
        assert evaluate(matrix, 1) == IDENTITY
        tangent = evaluate(matrix, 1, derivative=True)
        exponents.append(tuple(word.count(letter) - word.count(letter.upper()) for letter in "ab"))
        tangents.append(tangent)
        print(word, exponents[-1], tangent)

    zero = tuple((0, 0, 0) for _ in range(3))
    assert tangents[3] == negative_sum(tangents[0], tangents[1])
    assert tangents[4] == negative_sum(tangents[2], zero)
    assert determinant(tuple(zip(*(tangent[0] for tangent in tangents[:3])))) == 4
    minor = determinant(tuple(zip(*(exponent + tangent[0] for exponent, tangent in zip(exponents, tangents)))))
    assert minor == 64
    print(f"First-order rank at +1: 3. Joint determinant: {minor}.")

    c = commutator(A, B)
    weight_four = commutator(commutator(c, A), A)
    matrix = burau(weight_four)
    assert evaluate(matrix, -1) == IDENTITY and evaluate(matrix, -1, derivative=True) == zero
    assert evaluate(matrix, 1, derivative=True)[0] == (8, 4, 0)

    square_commutator = burau(commutator(A + A, B + B))
    assert evaluate(square_commutator, 1) == IDENTITY
    assert evaluate(square_commutator, 1, derivative=True) == zero
    assert evaluate(square_commutator, -1, derivative=True)[1][1] == -8
    print("Exact witnesses distinguish the joint filter from the first-order filter at -1.")


if __name__ == "__main__":
    main()
