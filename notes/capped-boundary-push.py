"""Exclude bounded syllable patterns in three complementary triple twists."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache, lru_cache, reduce
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
from runpy import run_path

notes = Path(__file__).resolve().parent
artin = run_path(str(notes / 'modular-witnesses.py'))
affine = run_path(str(notes / 'fold-peripheral-family-pairs/affine_peripheral_search.py'))
arc = run_path(str(notes / 'arc-pair-search.py'))
multiply, eye = artin['multiply'], artin['IDENTITY']
span = {0: 1, 1: 1, 2: 1}
one = {0: 1}
triple = (1, 2) * 3
bridges = tuple(tuple(range(3, i, -1)) for i in range(4))
twists = tuple(artin['inverse'](word) + triple + word for word in bridges)


def add(*polynomials):
    coefficients = Counter()
    for polynomial in polynomials:
        coefficients.update(polynomial)
    return {d: c for d, c in coefficients.items() if c}


def translate(poly, degree, sign=1):
    return {d + degree: sign * c for d, c in poly.items()}


def neg(poly):
    return translate(poly, 0, -1)


def poly_mul(a, b):
    return artin['dot']((a,), (b,))


def scale(poly, matrix):
    return tuple(tuple(poly_mul(poly, p) for p in row) for row in matrix)


def trace(matrix):
    return add(*(matrix[i][i] for i in range(3)))


def matrix_sum(left, right):
    return tuple(tuple(add(a, b) for a, b in zip(row, other))
                 for row, other in zip(left, right))


def artin_power(word, n):
    return (word if n >= 0 else artin['inverse'](word)) * abs(n)


def braid_word(colors, exponents):
    return artin['reduce_word'](letter for i, n in zip(colors, exponents)
                               for letter in artin_power(twists[i], n))


def check_frames():
    last_axis = (one, {0: 1, 1: 1}, span)
    axes = tuple(tuple(row[0] for row in multiply(artin['burau'](artin['inverse'](w)),
                                                  tuple((p,) for p in last_axis)))
                 for w in bridges)
    covectors = tuple(artin['burau'](w)[2] for w in bridges)
    for i in range(4):
        for j in range(4):
            expected = span if i == j else ({3: -1} if i < j else {-1: -1})
            assert artin['dot'](covectors[i], axes[j]) == expected
        correction = tuple(tuple(poly_mul(a, b) for b in covectors[i]) for a in axes[i])
        assert artin['burau'](twists[i]) == matrix_sum(scale({3: 1}, eye),
                                                      scale({0: 1, 1: -1}, correction))
    assert artin['burau'](sum(twists, ())) == scale({8: 1}, eye)
    # Columns for the first three axes are independent already at t=1.
    columns = tuple(tuple(sum(poly.values()) for poly in axis) for axis in axes[:3])
    determinant = sum((-1)**sum(i > j for k, i in enumerate(p) for j in p[k+1:])
                      * columns[0][p[0]] * columns[1][p[1]] * columns[2][p[2]]
                      for p in permutations(range(3)))
    assert abs(determinant) == 16


def normalized_power(i, n):
    # t^n (I + ((t^(-3n)-1)/span) C_i) is Laurent because the quotient is.
    ratio = ({k: 1 for k in range(-3*n, 0, 3)} if n >= 0
             else {k: -1 for k in range(0, -3*n, 3)})
    quotient = poly_mul(ratio, {0: 1, 1: -1})
    correction = tuple(tuple({} if r != i else span if j == i else
                             {3: -1} if i < j else {-1: -1}
                             for j in range(3)) for r in range(3))
    return scale({n: 1}, matrix_sum(eye, scale(quotient, correction)))


@cache
def span_power(n):
    return one if n == 0 else poly_mul(span, span_power(n - 1))


def coefficient_matrices(colors):
    matrices = {0: eye}
    for i, color in reversed(tuple(enumerate(colors))):
        for key, matrix in tuple(matrices.items()):
            shifted = scale(span, matrix)
            off_diagonal = tuple(add(*(
                neg(translate(matrix[j][k], 3 if color < j else -1, 1))
                for j in range(3) if j != color)) for k in range(3))
            default = tuple(tuple(neg(x) for x in off_diagonal) if j == color else row
                            for j, row in enumerate(shifted))
            correction = tuple(tuple(add(x, y) for x, y in zip(off_diagonal, row))
                               if j == color else ({}, {}, {}) for j, row in enumerate(shifted))
            matrices[key] = default
            matrices[key | (1 << i)] = correction
    matrices[0] = matrix_sum(matrices[0], scale(neg(span_power(len(colors))), eye))
    return matrices


@lru_cache(maxsize=8)
def matrix_terms(colors):
    matrices = coefficient_matrices(colors)
    terms = {}
    for key, matrix in matrices.items():
        slope = tuple(-3 if key >> i & 1 else 0 for i in range(len(colors)))
        entries = sum(matrix, ())
        degrees = set().union(*entries)
        for degree in degrees:
            terms[slope, degree] = tuple(p.get(degree, 0) for p in entries)
    return terms


def balanced_lattice(colors, residues):
    """Signed color totals zero, and fixed exponent parities."""
    positions = tuple(tuple(j for j, c in enumerate(colors) if c == i) for i in range(3))
    base = list(residues)
    directions = []
    for occurrence in positions:
        if not occurrence:
            continue
        residue_sum = sum(residues[j] for j in occurrence)
        if residue_sum % 2:
            return None
        pivot = occurrence[-1]
        base[pivot] -= residue_sum
        for j in occurrence[:-1]:
            directions.append(tuple(2 if k == j else -2 if k == pivot else 0
                                    for k in range(len(colors))))
    return tuple(base), tuple(directions)


def integer_product(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b)) for row in a)



int_eye = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))


def minus_unit_matrix(i, residue, n):
    value = tuple(tuple(int(r == c) - 2 * int(r == i) * residue for c in range(3))
                  for r in range(3))
    derivative = tuple(tuple(0 if r != i else 3 * n * (-1)**residue
                             + (4 * residue if i < c else -4 * residue if i > c else 0)
                             for c in range(3)) for r in range(3))
    return value, derivative


def derivative_at_negative_unit(colors, residues, exponents):
    value = int_eye
    derivative = ((0, 0, 0),) * 3
    for color, residue, n in zip(colors, residues, exponents):
        m, d = minus_unit_matrix(color, residue, n)
        dm, vd = integer_product(derivative, m), integer_product(value, d)
        derivative = tuple(tuple(a + b for a, b in zip(r, s)) for r, s in zip(dm, vd))
        value = integer_product(value, m)
    return value, sum(derivative, ())


def impose(origin, basis, coefficients, rhs):
    normal = tuple(affine['dot'](coefficients, v) for v in basis)
    offset = rhs - affine['dot'](coefficients, origin)
    if not any(normal):
        return None if offset else (origin, basis)
    solution = affine['integer_hyperplane'](normal, offset)
    if solution is None:
        return None
    point, directions = solution
    return (affine['add'](origin, affine['combine'](point, basis, len(origin))),
            tuple(affine['combine'](v, basis, len(origin)) for v in directions))


def derivative_lattice(colors, residues, origin, basis):
    value, constant = derivative_at_negative_unit(colors, residues, origin)
    if value != int_eye:
        return None
    columns = []
    for v in basis:
        _, d = derivative_at_negative_unit(colors, residues, affine['add'](origin, v))
        columns.append(tuple(a - b for a, b in zip(d, constant)))
    parameters = (0,) * len(basis)
    directions = tuple(affine['unit'](len(basis), i) for i in range(len(basis)))
    for i, offset in enumerate(constant):
        row = tuple(col[i] for col in columns)
        reduced = impose(parameters, directions, row, -offset)
        if reduced is None:
            return None
        parameters, directions = reduced
    return (affine['add'](origin, affine['combine'](parameters, basis, len(colors))),
            tuple(affine['combine'](v, basis, len(colors)) for v in directions))


def area_equations(colors):
    """Two possible zero run sums when a two-color projection has four runs."""
    for i, j in combinations(range(3), 2):
        indices = tuple(k for k, color in enumerate(colors) if color in (i, j))
        if not indices or {colors[k] for k in indices} != {i, j}:
            continue
        cuts = tuple(k for k, index in enumerate(indices)
                     if colors[index] != colors[indices[k - 1]])
        if len(cuts) != 4:
            continue
        first = indices[cuts[0]:cuts[1]]
        second = indices[cuts[1]:cuts[2]]
        yield tuple(tuple(int(k in run) for k in range(len(colors))) for run in (first, second))


def area_lattices(equations, start):
    if not equations:
        yield start
        return
    for row in equations[0]:
        reduced = impose(*start, row, 0)
        if reduced is not None and not has_zero_position(*reduced):
            yield from area_lattices(equations[1:], reduced)


def has_zero_position(origin, basis):
    return any(exponent == 0 and all(v[i] == 0 for v in basis)
               for i, exponent in enumerate(origin))


def solve(terms, origin, basis, seen, counts):
    if has_zero_position(origin, basis):
        return
    if not terms:
        yield origin, basis
        return
    counts['degree constraints'] += 1
    for normal, rhs in affine['equations'](terms):
        point, directions = affine['integer_hyperplane'](normal, rhs)
        new_origin = affine['add'](origin, affine['combine'](point, basis, len(origin)))
        new_basis = tuple(affine['combine'](v, basis, len(origin)) for v in directions)
        if has_zero_position(new_origin, new_basis):
            continue
        # A unimodular parameterization describes all points of this affine slice.
        key = affine['rref']([v + (0,) for v in new_basis] + [new_origin + (1,)])
        if key not in seen:
            seen.add(key)
            yield from solve(affine['restrict'](terms, point, directions), new_origin, new_basis,
                             seen, counts)


def color_patterns(size):
    def reduced_words(word):
        if len(word) == size:
            if word[-1] != word[0]:
                yield word
            return
        for color in range(3):
            if color != word[-1]:
                yield from reduced_words(word + (color,))

    for word in reduced_words((0, 1)):
        if any(word.count(i) == 1 for i in set(word)):
            continue
        if word != min(canonical(w[i:] + w[:i]) for w in (word, word[::-1]) for i in range(size)):
            continue
        yield word


def canonical(colors):
    indices = dict.fromkeys(colors)
    labels = {label: i for i, label in enumerate(indices)}
    return tuple(labels[label] for label in colors)


def exact_matrix(colors, exponents):
    return reduce(multiply, (normalized_power(i, n) for i, n in zip(colors, exponents)), eye)


@cache
def area_matrices():
    slopes = tuple(tuple(tuple(sum(d * c for d, c in p.items()) for p in row) for row in
                         normalized_power(i, 1)) for i in range(3))
    matrices = []
    for i, j in combinations(range(3), 2):
        ab, ba = integer_product(slopes[i], slopes[j]), integer_product(slopes[j], slopes[i])
        matrices.append(tuple(a - b for a, b in zip(sum(ab, ()), sum(ba, ()))))
    assert tuple(tuple(row[k] for k in (0, 1, 3)) for row in matrices) == (
        (1, -3, 3), (1, 1, 0), (0, 0, 1))
    return tuple(matrices)


def check_areas(colors, exponents, value):
    areas = []
    for i, j in combinations(range(3), 2):
        areas.append(sum(a * b for k, (x, a) in enumerate(zip(colors, exponents))
                         for y, b in zip(colors[k+1:], exponents[k+1:]) if x == i and y == j))
    second = tuple(sum(d * (d - 1) // 2 * c for d, c in p.items()) for row in value for p in row)
    assert second == tuple(sum(a * c for a, c in zip(areas, column))
                           for column in zip(*area_matrices()))
    for choices in area_equations(colors):
        if not any(areas):
            assert any(affine['dot'](row, exponents) == 0 for row in choices)


def direct_check(colors, exponents):
    value = exact_matrix(colors, exponents)
    word = braid_word(colors, exponents)
    original = artin['burau'](word)
    assert trace(original) == translate(trace(value), 2 * sum(exponents), 1)
    if all(sum(n for c, n in zip(colors, exponents) if c == i) == 0 for i in range(3)):
        check_areas(colors, exponents, value)
    if sum(exponents) == 0:
        assert (value == eye) == (original == eye)
        expected = scale(span_power(len(colors)), matrix_sum(value, scale({0: -1}, eye)))
        entries = sum(expected, ())
        replay = {((), d): tuple(p.get(d, 0) for p in entries) for d in set().union(*entries)}
        assert replay == affine['restrict'](matrix_terms(colors), exponents, ())
        residues = tuple(n % 2 for n in exponents)
        unit, derivative = derivative_at_negative_unit(colors, residues, exponents)
        assert unit == tuple(tuple(sum(c * (-1)**(d % 2) for d, c in p.items()) for p in r)
                             for r in value)
        assert derivative == tuple(sum(d * c * (-1)**((d - 1) % 2) for d, c in p.items())
                                   for r in value for p in r)
    return value == eye


def calibrate():
    check_frames()
    random = Random(7165)
    for colors in ((0, 1, 0, 1), (0, 1, 2, 0, 1, 2), (0, 1, 2, 1, 0, 1)):
        for _ in range(32):
            exponents = tuple(random.randrange(-3, 4) for _ in colors)
            direct_check(colors, exponents)
            balanced = list(exponents)
            for i in set(colors):
                balanced[colors.index(i)] -= sum(n for j, n in zip(colors, exponents) if i == j)
            direct_check(colors, tuple(balanced))
    print('Checked the exact frames and 192 direct trace and matrix comparisons.', flush=True)


def candidate_point(origin, basis):
    point = origin
    seed = 1
    while not all(point):
        point = affine['add'](origin, affine['combine'](tuple(seed**i for i in range(1, len(basis)+1)),
                                                        basis, len(origin)))
        seed += 1
    return point


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('minimum', type=int)
    parser.add_argument('maximum', nargs='?', type=int)
    args = parser.parse_args()
    maximum = args.maximum if args.maximum is not None else args.minimum
    if not 3 <= args.minimum <= maximum:
        parser.error('Need 3 <= MINIMUM <= MAXIMUM.')
    calibrate()
    for size in range(args.minimum, maximum + 1):
        counts = Counter()
        for colors in color_patterns(size):
            if len(set(colors)) < 3:
                continue
            counts['patterns'] += 1
            area_constraints = tuple(area_equations(colors))
            for residues in product((0, 1), repeat=size):
                lattice = balanced_lattice(colors, residues)
                if lattice is None:
                    continue
                counts['balanced parity patterns'] += 1
                start = derivative_lattice(colors, residues, *lattice)
                if start is None or has_zero_position(*start):
                    continue
                counts['specialization-compatible lattices'] += 1
                for branch in area_lattices(area_constraints, start):
                    counts['area-compatible lattices'] += 1
                    terms = affine['restrict'](matrix_terms(colors), *branch)
                    for origin, basis in solve(terms, *branch, set(), counts):
                        point = candidate_point(origin, basis)
                        assert direct_check(colors, point)
                        word = braid_word(colors, point)
                        assert any(arc['artin_image'](word, i, 4) != (i,) for i in range(1, 5))
                        print('WITNESS', colors, point, word, flush=True)
                        return
            print(size, colors, dict(counts), flush=True)
        print(size, 'finished', dict(counts), flush=True)


if __name__ == '__main__':
    main()
