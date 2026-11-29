"""Solve cabled arc transport by Laurent norms and exact periodic slopes."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
from runpy import run_path
import sys

from sympy import Poly, factor_list
from sympy.abc import x as variable

notes = Path(__file__).resolve().parent
source = run_path(str(notes / 'arc-cross-face.py'))
fold = run_path(str(notes / 'single-entry-search.py'))
add, neg, multiply, conjugate, mul = (source[key] for key in ("add", "neg", "multiply", "conjugate", "mul"))
one, zero, t, u = (source[key] for key in ("one", "zero", "t", "u"))
f, s = source["factor"], add(t, u)
burau, inverse, reduce_word = (fold[key] for key in ("burau", "inverse", "reduce_word"))
power = source["power"]

vertex_a = fold["FOLD"][1]
fold_b = fold["FOLD"][2]
vertex_c = inverse(fold_b) + vertex_a + fold_b
vertex_words = {"a": vertex_a, "c": vertex_c, "A": inverse(vertex_a), "C": inverse(vertex_c)}
middle_change = (1, 2)
cable = (2, 1, 1, 2)

def norm(poly):
    return mul(poly, conjugate(poly))


def shift(poly, degree, sign=1):
    return {k + degree: sign * value for k, value in poly.items()}


def divide_laurent(numerator, denominator):
    if not numerator:
        return {}
    rest, result = dict(numerator), {}
    low = min(numerator) - min(denominator)
    high = max(denominator)
    while rest:
        degree = max(rest) - high
        coeff, residual = divmod(rest[degree + high], denominator[high])
        if residual or degree < low:
            return None
        result[degree] = coeff
        rest = add(rest, shift(denominator, degree, -coeff))
    return result


def to_poly(poly):
    return Poly.from_dict({(degree,): coefficient for degree, coefficient in poly.items()},
                          variable, domain="ZZ")


@cache
def norm_shapes(items):
    desired = dict(items)
    if not desired:
        return ({},)
    width = max(desired)
    if desired.get(0, 0) <= 0 or min(desired) != -width:
        return ()
    integer_poly = to_poly(shift(desired, width))
    content, factors = factor_list(integer_poly)
    root_content = isqrt(abs(content))
    if root_content * root_content != abs(content):
        return ()
    shapes = []
    for powers in product(*(range(n + 1) for _, n in factors)):
        if sum(poly.degree() * e for (poly, _), e in zip(factors, powers)) != width:
            continue
        candidate = Poly(root_content, variable, domain="ZZ")
        for (poly, _), exponent in zip(factors, powers):
            candidate *= poly ** exponent
        as_dict = {degree[0]: int(coefficient) for degree, coefficient in candidate.as_dict().items()}
        if norm(as_dict) == desired:
            shapes.append(as_dict)
    return tuple(shapes)


def candidate_axes(reference):
    k = add(reference[0], neg(mul(add(one, u), reference[1])), mul(u, reference[2]))
    if abs(sum(value * (-1 if degree % 2 else 1) for degree, value in k.items())) != 1:
        return
    desired = divide_laurent(add(one, s, neg(norm(k))), s)
    if desired is None:
        return
    for shape in norm_shapes(tuple(sorted(desired.items()))):
        for unit, exponent in product((1, -1), range(3)):
            z = shift(shape, exponent, unit)
            q = divide_laurent(add(z, neg(k)), f)
            if q is not None:
                target = (z, mul(add(one, u), q), q)
                assert source["gram"](target) == neg(add(one, t))
                yield target


def half(poly):
    return sum(coefficient * Fraction(1, 2) ** degree for degree, coefficient in poly.items())


@cache
def half_matrix(word):
    return tuple(tuple(half(entry) for entry in row) for row in burau(word))


def multiply_vector(matrix, vector):
    return tuple(sum(a * b for a, b in zip(row, vector)) for row in matrix)


def project_half(column):
    values = tuple(half(poly) for poly in column)
    return multiply_vector(half_matrix(inverse(middle_change)), values)[1:]


def transverse(word):
    return tuple(row[1:] for row in half_matrix(word)[1:])


def unit_slope(vector):
    first, second = vector
    if first:
        return 1, second / first
    if second:
        return 0, 1
    return None


def v2(value):
    if value == 0:
        return float("inf")
    numerator, denominator = abs(value.numerator), value.denominator
    return ((numerator & -numerator).bit_length() - (denominator & -denominator).bit_length())


def sector(vector):
    y, z = map(Fraction, vector)
    va, vy = v2(z - y / 3), v2(y)
    vd, vm = v2(z - y * Fraction(4, 3)), v2(z - y * Fraction(8, 9))
    if va < vy:
        assert vd == vm
        return "a"
    if vy < va:
        assert vd == vm
        return "A"
    if vd < vm:
        return "c"
    if vm < vd:
        return "C"
    return None


def artin_prefix(letters):
    return reduce_word(artin for symbol in letters for artin in vertex_words[symbol])


@cache
def peel(slope):
    if slope is None:
        return None
    points, prefix, seen = [], [], {}
    while len(prefix) < 100:
        if slope in seen:
            return points, prefix, seen[slope]
        points.append(slope)
        seen[slope] = len(prefix)
        letter = sector(slope)
        if letter is None:
            return points, prefix, None
        prefix.append(letter)
        slope = unit_slope(multiply_vector(transverse(vertex_words[letter.swapcase()]), slope))
    return None


def aligned_words(target, reference):
    target_points, target_prefix, target_period = target
    reference_points, reference_prefix, reference_period = reference
    if target_period is None and reference_period is None:
        if target_points[-1] == reference_points[-1]:
            yield artin_prefix(target_prefix), (), artin_prefix(reference_prefix)
        return
    if target_period is None or reference_period is None:
        return
    for i in range(target_period, len(target_points)):
        for j in range(reference_period, len(reference_points)):
            if target_points[i] != reference_points[j]:
                continue
            loop = target_prefix[i:] + target_prefix[target_period:i]
            yield artin_prefix(target_prefix[:i]), artin_prefix(loop), artin_prefix(reference_prefix[:j])
            return


def project(column):
    return tuple(row[0] for row in multiply(burau(inverse(middle_change)),
                                            tuple((entry,) for entry in column)))[1:]


def pure_generators():
    for first, second in product(range(1, 5), repeat=2):
        if first >= second:
            continue
        path = tuple(range(second - 1, first, -1))
        yield path + (first, first) + inverse(path)


def folding_action_on_identity(artin_word):
    forward = {
        1: {1: (1,), 2: (-1, 2)},
        2: {1: (2,), 2: (2, -1, 2)},
        -1: {1: (1,), 2: (1, 2)},
        -2: {1: (1, -2, 1), 2: (1,)},
    }
    for letters in forward.values():
        letters.update({-letter: inverse(word) for letter, word in list(letters.items())})
    word = ()
    for generator in reversed(artin_word):
        if abs(generator) == 3:
            mapped = 1 if generator > 0 else -1
            word = reduce_word((mapped,) + fold["substitute"](word, forward[mapped]))
        else:
            word = fold["substitute"](word, forward[generator])
    return word


def mixed_words(samples):
    random = Random(236581)
    for index in range(samples):
        if index % 3 == 0:
            left = tuple(random.choice((1, -1, 2, -2)) for _ in range(random.randrange(3, 10)))
            right = tuple(random.choice((1, -1, 2, -2)) for _ in range(random.randrange(3, 10)))
        elif index % 3 == 1:
            left = (random.choice((1, -1)),) * (4 * random.randrange(1, 4))
            right = tuple(random.choice((1, -1, 2, -2)) for _ in range(random.randrange(3, 10)))
        else:
            left = tuple(random.choice((1, -1, 2, -2)) for _ in range(random.randrange(5, 13)))
            right = (random.choice((2, -2)),) * (4 * random.randrange(1, 4))
        word = reduce_word(left + right + inverse(left) + inverse(right))
        yield fold["substitute"](word, fold["FOLD"])


def apply_transverse(word, vector):
    matrix = tuple(row[1:] for row in burau(word)[1:])
    return tuple(add(*(mul(a, b) for a, b in zip(row, vector))) for row in matrix)


def wedge(x, y):
    return add(mul(x[0], y[1]), neg(mul(x[1], y[0])))


def vanishing_order(poly):
    if not poly:
        return None
    for order in range(len(poly)):
        value = half(poly)
        if value:
            return order, value
        poly = {d - 1: d * c for d, c in poly.items() if d}
    raise AssertionError('A nonzero Laurent polynomial cannot have that many zero derivatives')


def projective_turns(loop, reference, target):
    """Return None for an all-power solution, or the only possible integer turns."""
    once = apply_transverse(loop, reference)
    displacement = vanishing_order(wedge(reference, once))
    required = vanishing_order(wedge(reference, target))
    if displacement is None:
        return None if required is None else ()
    if required is None:
        return (0,)
    if displacement[0] != required[0]:
        return ()
    anchor = next(i for i, p in enumerate(reference) if half(p))
    q = tuple(Fraction(half(p)) for p in (reference[anchor], once[anchor], target[anchor]))
    rv, ov, tv = q
    eigenvalue = ov / rv
    matrix = transverse(loop)
    determinant = matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    multiplier = determinant / eigenvalue**2
    order_per_turn = v2(multiplier)
    assert order_per_turn
    target_power = 1 + (multiplier - 1) * required[1] * ov / (displacement[1] * tv)
    if not target_power or v2(target_power) % order_per_turn:
        return ()
    n = v2(target_power) // order_per_turn
    return (n,) if multiplier**n == target_power else ()


def in_middle_frame(word):
    return reduce_word(middle_change + word + inverse(middle_change))


def normalize_transport(word, reference, target):
    matrix = burau(word)
    scalar = matrix[1][1]
    assert norm(scalar) == one
    image = multiply(matrix, tuple((p,) for p in reference))
    normalized = tuple(mul(row[0], conjugate(scalar)) for row in image)
    exact_image, exact_target = (project(column) for column in (normalized, target))
    anchor = next(i for i, p in enumerate(exact_target) if p)
    if not exact_image[anchor]:
        return None
    exponent = min(exact_image[anchor]) - min(exact_target[anchor])
    if tuple(shift(p, -exponent, (-1)**(exponent % 2)) for p in exact_image) != exact_target:
        return None
    answer = reduce_word(power((2,), exponent) + word)
    matrix = burau(answer)
    applied = multiply(matrix, tuple((entry,) for entry in reference))
    assert tuple(row[0] for row in applied) == tuple(mul(matrix[1][1], x) for x in target)
    return answer


def check_kernel(word):
    assert burau(word) == fold['IDENTITY']
    folded = folding_action_on_identity(word)
    if folded:
        names = {value: name for name, value in fold['SYMBOLS'].items()}
        Path('WITNESS-cabled-arc-Artin.txt').write_text(' '.join(map(str, word)) + '\n')
        Path('WITNESS-cabled-arc-folded.txt').write_text(''.join(names[l] for l in folded) + '\n')
        print('WITNESS', word, folded, flush=True)
        raise SystemExit(0)


def carried_twist(word):
    return reduce_word(word + (1,) + inverse(word))


def check_stabilizing_loop(loop, reference_word):
    twist = carried_twist(reference_word)
    check_kernel(reduce_word(loop + twist + inverse(loop) + inverse(twist)))


def transports(reference, target, reference_word, counts):
    target_slope = unit_slope(project_half(target))
    target_peel = peel(target_slope)
    if target_peel is None:
        counts['target unresolved'] += 1
        return
    ref_vector, tar_vector = (project(column) for column in (reference, target))
    for exponent in (0, 1):
        cable_word = cable * exponent
        slope = unit_slope(multiply_vector(transverse(cable_word),
                                                          project_half(reference)))
        reference_peel = peel(slope)
        if reference_peel is None:
            counts['reference unresolved'] += 1
            continue
        for left, loop, right in aligned_words(target_peel, reference_peel):
            counts['matching half slopes'] += 1
            suffix = reduce_word(inverse(right) + cable_word)
            if loop:
                counts['periodic matches'] += 1
                turns = projective_turns(loop, apply_transverse(suffix, ref_vector),
                                         apply_transverse(inverse(left), tar_vector))
                if turns is None:
                    counts['stable loop lines'] += 1
                    # Squaring the Laurent eigenvalue removes the sign discrepancy with Y powers.
                    stable = in_middle_frame(inverse(suffix) + loop + loop + suffix)
                    stabilized = normalize_transport(stable, reference, reference)
                    assert stabilized is not None
                    check_stabilizing_loop(stabilized, reference_word)
                    turns = (0, 1)
                elif turns:
                    counts['finite-turn matches'] += 1
                    counts['largest necessary turn'] = max(counts['largest necessary turn'], abs(turns[0]))
            else:
                turns = (0,)
            for turn in turns:
                raw = in_middle_frame(left + power(loop, turn) + suffix)
                answer = normalize_transport(raw, reference, target)
                if answer is not None:
                    yield answer


def calibrate():
    loop = vertex_a
    first, second = {0: 1, 1: 1}, {1: 1}
    assert projective_turns(loop, (first, second), (first, second)) is None
    power_poly = one
    checked = 0
    for _ in range(1, 7):
        power_poly = mul(power_poly, {0: -1, 1: 2})
        reference = first, add(second, power_poly)
        for n in range(-8, 9):
            target = apply_transverse(power(loop, n), reference)
            assert projective_turns(loop, reference, target) == (n,)
            checked += 1
    print(f'Checked {checked} signed turns across six orders of contact and a fixed Laurent line.', flush=True)


def reference_columns(radius):
    generators = tuple(pure_generators())
    directions = generators + tuple(inverse(word) for word in generators)
    matrices = tuple(burau(word) for word in directions)
    split = len(generators)

    def walk(word, column, last, depth):
        yield word, tuple(row[0] for row in column)
        if depth == radius:
            return
        for i, (generator, matrix) in enumerate(zip(directions, matrices)):
            if last is not None and i == (last + split) % (2*split):
                continue
            yield from walk(reduce_word(generator + word), multiply(matrix, column), i, depth+1)

    yield from walk((), ((one,), ({},), ({},)), None, 0)


def main(radius, mixed=0):
    calibrate()
    counts = Counter()
    tested = {}
    collection = (((word, tuple(row[0] for row in burau(word))) for word in mixed_words(mixed))
                  if mixed else reference_columns(radius))
    for word, reference in collection:
        leading = min(reference[0]) if reference[0] else 0
        key = tuple(tuple(sorted(shift(poly, -leading).items())) for poly in reference)
        if key in tested:
            old = tested[key]
            if word != old:
                difference = reduce_word(carried_twist(word) + inverse(carried_twist(old)))
                if difference:
                    check_kernel(difference)
                counts['duplicate reference comparisons'] += 1
            continue
        tested[key] = word
        counts['distinct reference columns'] += 1
        for target in candidate_axes(reference):
            counts['candidate axes'] += 1
            for solution in transports(reference, target, word, counts):
                counts['exact transports'] += 1
                first = carried_twist(reduce_word(solution + word))
                check_kernel(reduce_word(first + (3,) + inverse(first) + (-3,)))
        if counts['distinct reference columns'] % 32 == 0:
            print(dict(counts), flush=True)
    print('finished', dict(counts), flush=True)


if __name__ == '__main__':
    main(*(int(arg) for arg in sys.argv[1:]))
