"""Recheck the three low-degree ingredients by exact Laurent arithmetic."""

from functools import reduce
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path


def sign(exponent):
    return -1 if exponent % 2 else 1


def at_sign(poly, point):
    return sum(c * (1 if point == 1 else sign(m)) for m, c in poly.items())


def at_i(poly):
    residues = [sum(c for m, c in poly.items() if m % 4 == r) for r in range(4)]
    return residues[0] - residues[2], residues[1] - residues[3]


def at_cube_root(poly):
    residues = [sum(c for m, c in poly.items() if m % 3 == r) for r in range(3)]
    return residues[0] - residues[2], residues[1] - residues[2]


def deriv_at_negative_one(poly):
    return sum(m * c * sign(m - 1) for m, c in poly.items())


def z_matrix(t_matrix):
    return tuple(tuple({m: sign(m) * c for m, c in poly.items()} for poly in row) for row in t_matrix)


def numeric_mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def specializes_with_squares(swap, turn, identity):
    def at_one(m):
        return tuple(tuple(at_sign(p, 1) for p in row) for row in m)

    involution = at_one(turn)
    swap = at_one(swap)
    inert = at_one(identity)
    v = (0, 2, -1)
    assert tuple(sum(a * b for a, b in zip(row, v)) for row in involution) == (0, -2, 1)
    cases = 0
    for n in range(2, 13, 2):
        for bits in product((0, 1), repeat=n):
            if sum(bits) % 2 == 0:
                continue
            specialized = reduce(numeric_mul, (
                numeric_mul(involution if bit else inert, swap) for bit in bits), inert)
            assert numeric_mul(specialized, specialized) == inert
            gamma = sum(bits[1::2]) % 2
            square = (1 - specialized[0][0]) // 4
            assert square >= 0 and 1 - specialized[0][0] == 4 * square
            root = next(k for k in range(n + 1) if k * k == square)
            assert root % 2 == gamma
            cases += 1
    return cases


def checks_for_arcs(arithmetic, swap, identity):
    rng = Random(201637)
    mul = arithmetic["matrix_mul"]
    signed = (-3, -2, -1, 1, 2, 3)
    rotations = 0
    for _ in range(240):
        n = rng.choice((2, 4, 6, 8, 10))
        interiors = [[rng.choice(signed) for _ in range(rng.randrange(4))] for _ in range(n)]
        if sum(map(len, interiors)) % 2 == 0:
            interiors[0].append(1)
        powers = []
        for interior in interiors:
            start = rng.randrange(-6, 7)
            powers.append([start, *interior, -start - sum(interior)])
        arcs = [z_matrix(arithmetic["arc"](exponents)) for exponents in powers]
        turns = [mul(arc, swap) for arc in arcs]
        turns_count = [len(p) - 1 for p in powers]
        derivatives = []
        for exponents, arc in zip(powers, arcs):
            derivative = sum(sign(j-1 + sum(exponents[j:])) for j in range(1, len(exponents)))
            assert deriv_at_negative_one(arc[2][1]) == derivative
            derivatives.append(derivative)
        for i in range(n):
            matrix = reduce(mul, [turns[(i+j) % n] for j in range(n)], identity)
            assert at_sign(matrix[0][0], -1) == 1
            assert at_sign(matrix[2][2], -1) == -1
            gamma = sum(turns_count[(i+j) % n] for j in range(1, n, 2)) % 2
            assert at_i(matrix[0][0]) == (sign(gamma), 0)
            support = [[j for j, entry in enumerate(row) if at_cube_root(entry) != (0, 0)]
                       for row in matrix]
            assert all(len(row) == 1 for row in support)
            permutation = [row[0] for row in support]
            assert sorted(permutation) == [0, 1, 2]
            assert sum(i != j for i, j in enumerate(permutation)) == 2
            expected = sum(
                sign(sum(turns_count[(i+k) % n] for k in range(j))) * derivatives[(i+j) % n]
                for j in range(1, n, 2)
            )
            assert deriv_at_negative_one(matrix[2][0]) == expected
            assert expected % 2 == gamma
            rotations += 1
    return rotations


def degree_controls(arithmetic, swap, turn, identity):
    mul, add, scale = (arithmetic[name] for name in ("matrix_mul", "add", "scale"))
    conjugator = mul(mul(swap, turn), swap)
    half = reduce(mul, (swap, turn, swap, turn, swap), identity)
    a = z_matrix(arithmetic["power_a"](1))
    a_inverse = z_matrix(arithmetic["power_a"](-1))
    controls = (
        (identity, identity, {}),
        (swap, swap, {-1: 1, 0: 2, 1: 1}),
        (conjugator, conjugator, {-3: 1, -2: 2, -1: 3, 0: 4, 1: 3, 2: 2, 3: 1}),
        (mul(half, a), mul(a_inverse, half), {-3: 1, -2: 4, -1: 8, 0: 10, 1: 8, 2: 4, 3: 1}),
    )
    for conjugacy, inverse, target in controls:
        assert mul(conjugacy, inverse) == identity
        matrix = mul(mul(conjugacy, turn), inverse)
        assert mul(matrix, matrix) == identity
        assert add({0: 1}, scale(-1, matrix[0][0])) == target
        assert at_cube_root(target) in ((0, 0), (1, 0))


def main():
    directory = Path(__file__).resolve().parent.parent
    arithmetic = run_path(str(directory / "fold-four-reflection-gaps" / "check_extrema.py"))
    swap, turn, identity = [z_matrix(arithmetic[name]) for name in ("swap", "T", "identity")]
    cases = specializes_with_squares(swap, turn, identity)
    rotations = checks_for_arcs(arithmetic, swap, identity)
    degree_controls(arithmetic, swap, turn, identity)
    print(f"Verified {cases} parity patterns and {rotations} exact Laurent derivative rotations")
    print("Verified involutive controls of degrees zero, one, and three")


if __name__ == "__main__":
    main()
