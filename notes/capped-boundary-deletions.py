"""Combine the first three free deletions with integral Laurent matrix tests."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd
from pathlib import Path
from random import Random
from runpy import run_path

notes = Path(__file__).resolve().parent
push = run_path(str(notes / 'capped-boundary-push.py'))
affine, artin = push['affine'], push['artin']


def cyclic_runs(blocks):
    runs = []
    for color, exponent in blocks:
        if runs and runs[-1][0] == color:
            runs[-1] = color, affine['add'](runs[-1][1], exponent)
        else:
            runs.append((color, exponent))
    if len(runs) > 1 and runs[0][0] == runs[-1][0]:
        color, last = runs.pop()
        runs[0] = color, affine['add'](runs[0][1], last)
    return tuple(runs)


def lattice_key(origin, basis):
    return affine['rref']([origin + (1,)] + [direction + (0,) for direction in basis])


def deleted_word_identities(runs, origin, basis, seen):
    if not runs:
        yield origin, basis
        return
    for i, (_, exponent) in enumerate(runs):
        if sum(bool(c) for c in exponent) == 1:
            continue
        narrowed = push['impose'](origin, basis, exponent, 0)
        if narrowed is None or push['has_zero_position'](*narrowed):
            continue
        remaining = cyclic_runs(runs[:i] + runs[i+1:])
        key = remaining, lattice_key(*narrowed)
        if key not in seen:
            seen.add(key)
            yield from deleted_word_identities(remaining, *narrowed, seen)
        if narrowed == (origin, basis):
            # This run vanishes everywhere on the current lattice.
            return


def deletion_lattices(colors):
    size = len(colors)
    basis = tuple(affine['unit'](size, i) for i in range(size))
    lattices = [((0,) * size, basis)]
    for omitted in range(3):
        runs = cyclic_runs((color, basis[i]) for i, color in enumerate(colors)
                           if color != omitted)
        seen = set()
        result = {}
        for lattice in lattices:
            for narrowed in deleted_word_identities(runs, *lattice, seen):
                result[lattice_key(*narrowed)] = narrowed
        lattices = list(result.values())
    return lattices


def free_spelling(colors, exponents, omitted=None):
    return tuple((color + 1 if n > 0 else -color - 1)
                 for color, n in zip(colors, exponents) if color != omitted for _ in range(abs(n)))


def specified_exponents(origin, basis):
    even_basis = tuple(tuple(2 * x for x in direction) for direction in basis)
    for residues in product((0, 1), repeat=len(basis)):
        base = affine['add'](origin, affine['combine'](residues, basis, len(origin)))
        yield base, even_basis


add, neg, multiply, poly_mul, scale, matrix_sum = (
    push[key] for key in ('add', 'neg', 'multiply', 'poly_mul', 'scale', 'matrix_sum'))
identity2 = (({0: 1}, {}), ({}, {0: 1}))
identity3 = push['eye']


def inverse2(matrix):
    (a, b), (c, d) = matrix
    return ((d, neg(b)), (neg(c), a))


# The determinant-one lifts of the two-color ping-pong matrices. We use
# t=s^6 so all projected slopes are multiples of six on the parity lattices.
s0 = (({-9: 1}, {15: 1, 9: -1}), ({}, {9: 1}))
s1 = (({9: 1}, {}), ({-9: 1, -15: -1}, {-9: 1}))
s2 = inverse2(multiply(s0, s1))
auxiliary = (s0, s1, s2)


@cache
def deletion_projectors(color):
    degree = (9, 9, 6)[color]
    top, bottom = {degree: 1}, {-degree: 1}
    matrix = auxiliary[color]
    positive = matrix_sum(matrix, scale(neg(bottom), identity2))
    negative = matrix_sum(scale(top, identity2), scale({0: -1}, matrix))
    expected = tuple(tuple({} for _ in range(2)) for _ in range(2))
    assert multiply(positive, negative) == expected
    return ((degree, positive), (-degree, negative)), add(top, neg(bottom))


@cache
def burau_projectors(color):
    span = push['span']
    selected = tuple(tuple({} if i != color else span if j == color else
                           {3: -1} if i < j else {-1: -1}
                           for j in range(3)) for i in range(3))
    other = matrix_sum(scale(span, identity3), scale({0: -1}, selected))
    return ((0, other), (-3, selected)), span


def entry_terms(coefficients):
    terms = {}
    for slope, matrix in coefficients.items():
        entries = sum(matrix, ())
        for degree in set().union(*entries):
            terms[slope, degree] = tuple(p.get(degree, 0) for p in entries)
    return terms


def product_terms(colors, origin, basis, projectors, identity):
    """Expand after restricting to the exponent lattice to combine equal slopes early."""
    zero = (0,) * len(basis)
    coefficients = {zero: identity}
    total_denominator = {0: 1}
    zero_matrix = tuple(tuple({} for _ in row) for row in identity)
    for position, color in enumerate(colors):
        modes, denominator = projectors(color)
        total_denominator = poly_mul(total_denominator, denominator)
        updated = {}
        for degree, projector in modes:
            shifted = scale({degree * origin[position]: 1}, projector)
            slope = tuple(degree * direction[position] for direction in basis)
            for former, matrix in coefficients.items():
                product_matrix = multiply(matrix, shifted)
                key = affine['add'](slope, former)
                updated[key] = matrix_sum(updated.get(key, zero_matrix), product_matrix)
        coefficients = {key: m for key, m in updated.items() if any(sum(m, ()))}
    expected = scale(neg(total_denominator), identity)
    coefficients[zero] = matrix_sum(coefficients.get(zero, zero_matrix), expected)
    return entry_terms(coefficients)


def fourth_spelling(word):
    translations = {1: (1,), -1: (-1,), 2: (2,), -2: (-2,), 3: (-2, -1), -3: (1, 2)}
    return artin['reduce_word'](letter for value in word for letter in translations[value])


def direct_auxiliary(colors, exponents):
    matrices = []
    for i, n in zip(colors, exponents):
        power = auxiliary[i] if n >= 0 else inverse2(auxiliary[i])
        matrices.extend((power,) * abs(n))
    return reduce(multiply, matrices, identity2)


def check_auxiliary(colors, exponents):
    direct = direct_auxiliary(colors, exponents)
    assert (direct == identity2) == (not fourth_spelling(free_spelling(colors, exponents)))
    denominator = reduce(poly_mul, (deletion_projectors(i)[1] for i in colors), {0: 1})
    target = scale(denominator, matrix_sum(direct, scale({0: -1}, identity2)))
    assert entry_terms({(): target}) == product_terms(colors, exponents, (), deletion_projectors, identity2)


def calibrate():
    push['calibrate']()
    random = Random(61540)
    patterns = list(push['color_patterns'](8)) + list(push['color_patterns'](9))
    patterns.append((0, 1, 0, 1, 2, 1, 0, 1, 0, 2))  # A triple commutator pattern.
    checked = positive = 0
    for colors in patterns:
        bases = [lattice_key(*v) for v in deletion_lattices(colors)]
        points = [tuple(random.choice((-2, -1, 1, 2)) for _ in colors) for _ in range(160)]
        if len(colors) == 10:
            points.append((1, 1, -1, -1, 1, 1, 1, -1, -1, -1))
        for exponents in points:
            direct = all(not artin['reduce_word'](free_spelling(colors, exponents, i)) for i in range(3))
            assert direct == any(affine['lies_in_span'](exponents + (1,), key) for key in bases)
            checked += 1
            positive += direct
    assert positive
    for colors in ((0, 1, 2), (0, 1, 2, 1, 2, 0), (0, 1, 2, 0, 1, 2)):
        for _ in range(32):
            check_auxiliary(colors, tuple(random.randrange(-3, 4) for _ in colors))
    check_auxiliary((0, 1, 2), (1, 1, 1))
    print(f'Checked {checked} direct deletion comparisons with {positive} positive controls, '
          'and 97 fourth-deletion matrix comparisons.', flush=True)


def multiply_form(polynomial, form):
    updated = Counter()
    for word, coefficient in polynomial.items():
        for i, value in enumerate(form):
            if value:
                updated[tuple(sorted(word + (i,)))] += coefficient * value
    return {word: coefficient for word, coefficient in updated.items() if coefficient}


def linear_product(*forms):
    return reduce(multiply_form, forms, {(): 1})


def primitive_polynomial(polynomial):
    terms = tuple(sorted((word, n) for word, n in polynomial.items() if n))
    if not terms:
        return ()
    content = gcd(*(n for _, n in terms))
    if terms[0][1] < 0:
        content = -content
    return tuple((word, n // content) for word, n in terms)


@cache
def slope_products():
    slopes = tuple(tuple(tuple(sum(d*c for d, c in p.items()) for p in row) for row in
                         push['normalized_power'](i, 1)) for i in range(3))
    return {word: sum(reduce(push['integer_product'], (slopes[i] for i in word)), ())
            for word in permutations(range(3))}


def cubic_obstruction(colors, basis):
    """Test whether a cubic coefficient is a product of required nonzero powers."""
    forms = tuple(zip(*basis))
    coefficients = defaultdict(Counter)
    for indices in combinations(range(len(colors)), 3):
        word = tuple(colors[i] for i in indices)
        if len(set(word)) == 3:
            coefficients[word].update(linear_product(*(forms[i] for i in indices)))
    first_matrix = [Counter() for _ in range(9)]
    fourth_deletion = defaultdict(Counter)
    for word, polynomial in coefficients.items():
        for values, scale_factor in zip(first_matrix, slope_products()[word]):
            if scale_factor:
                values.update({key: scale_factor * n for key, n in polynomial.items()})
        for color in (0, 1):
            image = tuple(color if i == 2 else i for i in word)
            fourth_deletion[image].subtract(polynomial)
    tests = {primitive_polynomial(poly) for poly in (*first_matrix, *fourth_deletion.values())} - {()}
    if not tests:
        return False
    unique = set(forms)
    for triple in combinations_with_replacement(sorted(unique), 3):
        if primitive_polynomial(linear_product(*triple)) in tests:
            return True
    return False


short_parameters = {
    (0, 1, 0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2): (
        lambda a, b, c, d: (-c, b-a, c, -b, -d, b, -c, -b, d, a, -d, c, d),
    ),
    (0, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 2, 0, 2): (
        lambda a, b, c, d: (-c, -a, c, a, -d, -c, d-b, c, -a, -c, a, b-d, c, d),
        lambda a, b, c, d: (-c, -a, c, a+b, -d, -c, d, c, -a-b, -c, a, -d, c, d),
    ),
    (0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2): (
        lambda a, b, c, d, e: (-d, -a-b, c+d, a, -c, -e, c, -a, -c-d, a, e, b, -e, d, e),
    ),
    (0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 2, 0, 2): (
        lambda a, b, c, d, e: (-d, b, a+d, -b, -a, -e, -d, e-c, a+d, b, -a-d, -b, c-e, d, e),
        lambda a, b, c, d, e: (-d, -b, -c, a+b, c+d, -e, -d, e, -c, -a-b, c, b, -e, d, e),
    ),
}


def check_short_planes(colors, lattices):
    """Match the exact deletion lattices to the rank arguments in the notes."""
    parameters = short_parameters.get(colors, ())
    observed = {lattice_key(*lattice) for lattice in lattices}
    size = 5 if len(colors) == 15 else 4
    expected = {lattice_key((0,) * len(colors), tuple(f(*affine['unit'](size, j)) for j in range(size)))
                for f in parameters}
    assert observed == expected
    if len(colors) == 15 and colors[7] == 1 and lattices:
        assert all(cubic_obstruction(colors, basis) for _, basis in lattices)
    return len(parameters)


def search(minimum, maximum):
    for size in range(minimum, maximum + 1):
        counts = Counter()
        for colors in push['color_patterns'](size):
            if any(colors.count(i) < 3 for i in range(3)):
                continue
            counts['patterns'] += 1
            lattices = deletion_lattices(colors)
            if size <= 15:
                counts['rank or cubic exclusions'] += check_short_planes(colors, lattices)
                continue
            for origin, basis in lattices:
                counts['deletion lattices'] += 1
                assert not any(origin)
                if cubic_obstruction(colors, basis):
                    counts['cubic exclusions'] += 1
                    continue
                for base, even_basis in specified_exponents(origin, basis):
                    residues = tuple(n % 2 for n in base)
                    start = push['derivative_lattice'](colors, residues, base, even_basis)
                    if start is None or push['has_zero_position'](*start):
                        continue
                    counts['specialization-compatible lattices'] += 1
                    fourth = product_terms(colors, *start, deletion_projectors, identity2)
                    for deletion_lattice in push['solve'](fourth, *start, set(), counts):
                        counts['four-deletion lattices'] += 1
                        terms = product_terms(colors, *deletion_lattice, burau_projectors, identity3)
                        for point, directions in push['solve'](terms, *deletion_lattice, set(), counts):
                            exponents = push['candidate_point'](point, directions)
                            assert push['direct_check'](colors, exponents)
                            spelling = free_spelling(colors, exponents)
                            assert all(not artin['reduce_word'](free_spelling(colors, exponents, i))
                                       for i in range(3))
                            assert not fourth_spelling(spelling)
                            word = push['braid_word'](colors, exponents)
                            arc = push['arc']
                            assert any(arc['artin_image'](word, i, 4) != (i,) for i in range(1, 5))
                            print('WITNESS', colors, exponents, word, flush=True)
                            return
            if counts['patterns'] % 16 == 0:
                print(size, 'progress', dict(counts), flush=True)
        print(size, 'finished', dict(counts), flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('minimum', type=int)
    parser.add_argument('maximum', type=int)
    args = parser.parse_args()
    if not 9 <= args.minimum <= args.maximum:
        parser.error('Require 9 <= MINIMUM <= MAXIMUM.')
    calibrate()
    search(args.minimum, args.maximum)


if __name__ == '__main__':
    main()
