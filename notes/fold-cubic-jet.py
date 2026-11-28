"""Replay the exact folding Taylor calculations from fold-cubic-jet.md."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path


laurent = run_path(str(Path(__file__).with_name("free-group-ping-pong.py")))
s3_inv = laurent["mat"]((1, 0, 0), (0, 1, 0), (0, 1, laurent["monomial"](-1, -1)))
a_inv = laurent["product"](laurent["s1"], s3_inv)
b_inv = laurent["product"](laurent["s2"], a_inv, laurent["s2_inv"])

GENERATORS = {}
for letter, inv in (("a", a_inv), ("b", b_inv)):
    matrix = laurent[letter]
    assert laurent["product"](matrix, inv) == laurent["product"](inv, matrix) == laurent["identity"]
    GENERATORS[letter] = tuple(tuple(entry for row in m for entry in row) for m in (matrix, inv))


def binomial(exponent, degree):
    if exponent < 0:
        return (-1) ** degree * comb(degree - exponent - 1, degree)
    return comb(exponent, degree)


def jet_matrix(matrix, center, precision):
    return tuple(tuple(sum(c * binomial(e, k) * center ** ((e - k) % 2)
                           for e, c in entry.items())
                       for k in range(precision)) for entry in matrix)


def jet_product(left, right):
    precision = len(left[0])
    return tuple(tuple(sum(left[3 * i + h][r] * right[3 * h + j][k - r]
                           for h in range(3) for r in range(k+1))
                       for k in range(precision))
                 for i in range(3) for j in range(3))


def multiply(left, right):
    return jet_product(left[0], right[0]), jet_product(right[1], left[1])


def inverse(pair):
    return pair[1], pair[0]


def commutator(left, right):
    return multiply(multiply(multiply(left, right), inverse(left)), inverse(right))


def rank(rows):
    pivots = {}
    for row in rows:
        row = [Fraction(c) for c in row]
        for pivot, reduced in pivots.items():
            if row[pivot]:
                leading = row[pivot]
                row = [c - leading * d for c, d in zip(row, reduced)]
        pivot = next((i for i, entry in enumerate(row) if entry), None)
        if pivot is not None:
            pivots[pivot] = [c / row[pivot] for c in row]
    return len(pivots)


def flatten(pair):
    return tuple(c - int(i in (0, 4, 8) and j == 0)
                 for i, entry in enumerate(pair[0]) for j, c in enumerate(entry))


def jet_identity(precision):
    return tuple((int(i in (0, 4, 8)),) + (0,) * (precision - 1) for i in range(9))


def generator_pair(center, precision, even=False):
    def make(M, Inv):
        pair = jet_matrix(M, center, precision), jet_matrix(Inv, center, precision)
        return multiply(pair, pair) if even else pair
    return {letter: make(matrix, inv) for letter, (matrix, inv) in GENERATORS.items()}


def families(generators, last_weight):
    words = {"": commutator(generators["a"], generators["b"])}
    for weight in range(2, last_weight + 1):
        yield weight, words
        if weight < last_weight:
            words = {prefix + suffix: commutator(g, h)
                     for prefix, g in words.items() for suffix, h in generators.items()}


def linear_family(generators, weight):
    return next(words for n, words in families(generators, weight) if n == weight)


def jet_coefficient(pair, order):
    return tuple(entry[order] for entry in pair[0])


def matrix_power(pair, exponent):
    if exponent < 0:
        pair, exponent = inverse(pair), -exponent
    unit = jet_identity(len(pair[0][0]))
    result = unit, unit
    while exponent:
        if exponent % 2:
            result = multiply(result, pair)
        pair = multiply(pair, pair)
        exponent //= 2
    return result


def word_matrix(coeffs, words):
    precision = len(next(iter(words.values()))[0][0])
    unit = jet_identity(precision)
    matrix = unit, unit
    for name, power in coeffs.items():
        matrix = multiply(matrix, matrix_power(words[name], power))
    return matrix


def solve(columns, target):
    if not columns:
        assert not any(target)
        return ()
    n = len(columns)
    rows = [list(map(Fraction, [*entries, value])) for entries, value in zip(zip(*columns), target)]
    for j in range(n):
        i = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        scale = rows[j][j]
        rows[j] = [a / scale for a in rows[j]]
        for i in range(len(rows)):
            if i != j and rows[i][j]:
                scale = rows[i][j]
                rows[i] = [a - scale * b for a, b in zip(rows[i], rows[j])]
    assert not any(any(row) for row in rows[n:])
    return tuple(row[-1] for row in rows[:n])


def leading_magnus(suffix):
    result = {"ab": 1, "ba": -1}
    for sign in suffix:
        updated = {}
        for term, coefficient in result.items():
            updated[term + sign] = (updated.get(term + sign, 0) + coefficient)
            updated[sign + term] = (updated.get(sign + term, 0) - coefficient)
        result = updated
    return tuple(result.get("".join(word), 0) for word in product("ab", repeat=len(suffix) + 2))


def verify_lattice():
    generators = generator_pair(-1, 4)
    weights = {n: words for n, words in families(generators, 8) if n >= 5}
    assert all(not any(flatten(x)) for x in weights[8].values())
    for comms in weights.values():
        for matrix in comms.values():
            assert all(entry[:2] == jet_identity(2)[i] for i, entry in enumerate(matrix[0]))
    higher = tuple(jet_coefficient(weights[6][name], 3) for name in ("aaba", "abab", "bbab"))
    assert higher == (
        (0, -36, 0, 0, 0, 0, 0, -36, 0),
        (120, 108, -72, 0, -24, 0, 144, 108, -96),
        (-36, -36, 36, 0, 0, 0, -36, -36, 36),
    )
    for weight in (6, 7):
        for matrix in weights[weight].values():
            assert not any(jet_coefficient(matrix, 2))
            assert all(x.denominator == 1 for x in solve(higher, jet_coefficient(matrix, 3)))

    axis_names = ("aaa", "aab", "aba", "abb", "bba", "bbb")
    axes = [leading_magnus(name) for name in axis_names]
    assert rank(axes) == 6
    assert leading_magnus("baa") == leading_magnus("aba")
    assert leading_magnus("bab") == leading_magnus("abb")
    q5 = tuple(jet_coefficient(weights[5][name], 2) for name in ("aab", "abb"))
    assert q5 == (
        (0, 24, 0, 0, 0, 0, 0, 24, 0),
        (12, 12, -12, 0, 0, 0, 12, 12, -12),
    )
    assert [solve(q5, jet_coefficient(weights[5][name], 2)) for name in axis_names] == [
        (0, 0), (1, 0), (Fraction(-1, 2), 0), (0, 1), (0, -2), (0, 0),
    ]
    blind_axes = (
        {"aaa": 1}, {"aba": 2, "aab": 1}, {"bba": 1, "abb": 2}, {"bbb": 1},
    )
    assert [solve(higher, jet_coefficient(word_matrix(group, weights[5]), 3))
            for group in blind_axes] == [
        (Fraction(1, 6), 0, 0), (6, Fraction(-3, 2), Fraction(-9, 2)),
        (0, Fraction(9, 2), Fraction(27, 2)), (0, 0, Fraction(1, 6)),
    ]
    lifts = (
        {"aaa": 6, "aaba": -1},
        {"bbb": 6, "bbab": -1},
        {"aba": 2, "aab": 1, "bba": 1, "abb": 2, "aaba": -6, "abab": -3, "bbab": -9},
        {"aba": 4, "aab": 2, "aaba": -12, "abab": 3, "bbab": 9},
    )
    assert all(not any(flatten(word_matrix(coeffs, weights[5] | weights[6]))) for coeffs in lifts)
    return lifts


def verify_joint():
    # At plus one both squares have identity constant matrices.
    assert all(not any(flatten(g)) for g in generator_pair(1, 1, even=True).values())
    even_5 = [
        {"aaa": 24, "aaba": 11},
        {"aba": 16, "aab": 8, "aaba": -48, "aabb": -6, "bbab": 23},
        {"bba": 8, "abb": 16, "aaba": 5, "aabb": 18, "bbab": -54},
        {"bbb": 24, "bbab": 11},
    ]
    for center, precision in ((-1, 4), (1, 5)):
        generators = generator_pair(center, precision, even=True)
        words = linear_family(generators, 5) | linear_family(generators, 6)
        for factors in even_5:
            assert not any(flatten(word_matrix(factors, words)))
    # The quartic coefficient shows each Laurent matrix is nonidentity.
    generators = generator_pair(-1, 5, even=True)
    words = linear_family(generators, 5) | linear_family(generators, 6)
    assert all(any(flatten(word_matrix(factors, words))) for factors in even_5)
    return even_5


def row_echelon_lattice(vectors):
    rows = [list(vector) for vector in vectors if any(vector)]
    active = 0
    for column in range(len(rows[0])):
        pivot = next((i for i in range(active, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[active], rows[pivot] = rows[pivot], rows[active]
        for i in range(active + 1, len(rows)):
            while rows[i][column]:
                quotient = rows[i][column] // rows[active][column]
                rows[i] = [a - quotient * b for a, b in zip(rows[i], rows[active])]
                if rows[i][column]:
                    rows[i], rows[active] = rows[active], rows[i]
        if rows[active][column] < 0:
            rows[active] = [-a for a in rows[active]]
        for i in range(active):
            quotient = rows[i][column] // rows[active][column]
            rows[i] = [a - quotient * b for a, b in zip(rows[i], rows[active])]
        active += 1
    return [tuple(row) for row in rows[:active]]


def correction_data(order=4):
    generators = generator_pair(-1, order + 1)
    normal_zero = 2 * order + 2
    groups = dict(families(generators, normal_zero))
    assert all(not any(flatten(x)) for x in groups.pop(normal_zero).values())
    higher = []
    for weight in range(6, normal_zero):
        for v in groups[weight].values():
            entries = flatten(v)
            assert not any(value for i, value in enumerate(entries) if i % (order + 1) < 3)
            higher.append(tuple(x for k in range(3, order + 1) for x in jet_coefficient(v, k)))
    return groups, row_echelon_lattice(higher)


def verify_additive_corrections(order, lifts):
    groups, basis = correction_data(order)
    assert len(basis) == {4: 8, 5: 11}[order]
    for lift in lifts:
        matrix = word_matrix(lift, groups[5] | groups[6])
        vector = tuple(x for k in range(3, order + 1) for x in jet_coefficient(matrix, k))
        assert all(c.denominator == 1 for c in solve(basis, vector))
    print(f"Order {order}: rank-{len(basis)} correction lattice, projection index 72")


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, n):
    return tuple(n * x for x in a)


def matrix_product(a, b):
    return tuple(sum(a[3 * i + h] * b[3 * h + j] for h in range(3))
                 for i in range(3) for j in range(3))


def class_two_power(g, n):
    low, top = g
    square = matrix_product(low[:9], low[:9])
    return scale(low, n), add(scale(top, n), scale(square, n * (n - 1) // 2))


def class_two_product(g, h):
    g_low, g_top = g
    h_low, h_top = h
    return add(g_low, h_low), add(add(g_top, h_top), matrix_product(g_low[:9], h_low[:9]))


def bracket(g, h):
    g3, h3 = g[0][:9], h[0][:9]
    return add(matrix_product(g3, h3), scale(matrix_product(h3, g3), -1))


def reduce_generators(generators):
    """Change generators by Nielsen operations until low rows are in echelon form."""
    rows = list(generators)
    active = 0
    for column in range(27):
        pivot = next((i for i in range(active, len(rows)) if rows[i][0][column]), None)
        if pivot is None:
            continue
        rows[active], rows[pivot] = rows[pivot], rows[active]
        for i in range(active + 1, len(rows)):
            while rows[i][0][column]:
                quotient = rows[i][0][column] // rows[active][0][column]
                rows[i] = class_two_product(rows[i], class_two_power(rows[active], -quotient))
                if rows[i][0][column]:
                    rows[i], rows[active] = rows[active], rows[i]
        if rows[active][0][column] < 0:
            rows[active] = class_two_power(rows[active], -1)
        for i in range(active):
            quotient = rows[i][0][column] // rows[active][0][column]
            rows[i] = class_two_product(rows[i], class_two_power(rows[active], -quotient))
        active += 1
    assert all(not any(g[0]) for g in rows[active:])
    return rows[:active], rows[active:]


def from_matrix(pair):
    flattened = flatten(pair)
    assert not any(flattened[7 * i + j] for i in range(9) for j in range(3))
    return (tuple(c for j in (3, 4, 5) for c in jet_coefficient(pair, j)),
            jet_coefficient(pair, 6))


def verify_sixth_corrections(lifts):
    words_5_and_6 = {}
    high = []
    for weight, words in families(generator_pair(-1, 7), 14):
        if weight in (5, 6):
            words_5_and_6.update(words)
        if 6 <= weight < 14:
            high.extend(from_matrix(g) for g in words.values())
        if weight == 14:
            assert all(not any(flatten(g)) for g in words.values())
    basis, central = reduce_generators(high)
    assert len(basis) == 11
    center_basis = row_echelon_lattice(
        [g[1] for g in central] + [bracket(g, h) for g, h in combinations(basis, 2)])
    assert len(center_basis) == 5
    for word in lifts:
        corrected = from_matrix(word_matrix(word, words_5_and_6))
        coords = solve([g[0] for g in basis], corrected[0])
        assert all(c.denominator == 1 for c in coords)
        for g, c in zip(basis, coords):
            corrected = class_two_product(corrected, class_two_power(g, -int(c)))
        assert not any(corrected[0])
        assert all(c.denominator == 1 for c in solve(center_basis, corrected[1]))
    print("Order 6: rank-5 pure sixth-order correction lattice, projection index 72")


if __name__ == "__main__":
    lifts = verify_lattice()
    quartic = generator_pair(-1, 5)
    words = linear_family(quartic, 5) | linear_family(quartic, 6)
    witness = word_matrix(lifts[0], words)
    assert jet_coefficient(witness, 4) == (-30, -1302, 30, 0, 12, 0, -18, 234, 18)
    print("Order 3: rank-3 correction lattice, projection index 72")
    verify_joint()
    print("Verified four independent degree-five classes for the joint jets.")
    verify_additive_corrections(4, lifts)
    verify_additive_corrections(5, lifts)
    verify_sixth_corrections(lifts)
