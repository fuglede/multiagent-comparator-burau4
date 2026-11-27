"""Replay Bigelow's five-strand zero and Fullarton–Shadrach's search prefix."""

import argparse
from collections import Counter
from itertools import product
from math import gcd


def inverse(word):
    return tuple(-letter for letter in reversed(word))


def reduce_word(word):
    reduced = []
    for letter in word:
        if reduced and reduced[-1] == -letter:
            reduced.pop()
        else:
            reduced.append(letter)
    return tuple(reduced)


def substitute(images, word):
    return reduce_word(
        generator for letter in word
        for generator in (images[letter] if letter > 0 else inverse(images[-letter]))
    )


def artin_image(braid, meridian, strands):
    word = (meridian,)
    for letter in reversed(braid):
        index = abs(letter)
        images = {i: (i,) for i in range(1, strands + 1)}
        if letter > 0:
            images[index] = (index, index + 1, -index)
            images[index + 1] = (index,)
        else:
            images[index] = (index + 1,)
            images[index + 1] = (-index - 1, index, index + 1)
        word = substitute(images, word)
    return word


def coefficients(terms):
    result = Counter()
    for exponent, sign in terms:
        result[exponent] += sign
    return {exponent: count for exponent, count in result.items() if count}


def burau_identity(size):
    return [[{0: 1} if i == j else {} for j in range(size)] for i in range(size)]


def burau(braid, strands):
    matrix = burau_identity(strands)
    for letter in braid:
        index = abs(letter) - 1
        for row in matrix:
            left, right = row[index:index + 2]
            if letter > 0:
                terms = [*left.items()]
                terms.extend((exponent + 1, -coefficient) for exponent, coefficient in left.items())
                terms.extend((exponent + 1, coefficient) for exponent, coefficient in right.items())
                row[index:index + 2] = coefficients(terms), left
            else:
                terms = [*right.items()]
                terms.extend((exponent - 1, coefficient) for exponent, coefficient in left.items())
                terms.extend((exponent - 1, -coefficient) for exponent, coefficient in right.items())
                row[index:index + 2] = right, coefficients(terms)
    return matrix


def conjugate(permutation, other):
    """Compute p q p⁻¹ on tuples listing images of points."""
    return tuple(permutation[other[permutation.index(i)]] for i in range(len(permutation)))


def hurwitz(braid, permutations):
    result = list(permutations)
    for letter in braid:
        index = abs(letter) - 1
        left, right = result[index:index + 2]
        if letter > 0:
            result[index:index + 2] = conjugate(left, right), left
        else:
            inverted = tuple(right.index(i) for i in range(len(right)))
            result[index:index + 2] = right, conjugate(inverted, left)
    return tuple(result)


def bigelow():
    # Section 3, p. 403. Products act by left composition, as in the paper.
    psi1 = (-3, 2, 1, 1, 2, 4, 4, 4, 3, 2)
    psi2 = (-4, 3, 2, -1, -1, 2, 1, 1, 2, 2, 1, 4, 4, 4, 4, 4)
    meridian = artin_image(psi1 + inverse(psi2), 5, 5)
    midpoint = len(meridian) // 2
    conjugator = meridian[:midpoint]
    assert meridian[midpoint:] == (2,) + inverse(conjugator)
    # The cut subgroup has generator v = m4 m5, written 5 below. The
    # remaining generator u = m4, written 4, crosses the cut once.
    cut_word = substitute({1: (1,), 2: (2,), 3: (3,), 4: (4,), 5: (-4, 5)}, conjugator)
    level = 0
    terms = []
    for letter in cut_word:
        if letter == 4:
            terms.append((level, 1))
        elif letter == -4:
            terms.append((level - 1, -1))
        degree = 2 if abs(letter) == 5 else 1
        level += degree if letter > 0 else -degree
    assert len(terms) == 50 and not coefficients(terms)
    # The list printed in the paper has a common deck shift of three.
    crossings_per_exponent = Counter(exponent for exponent, _ in terms)
    assert tuple(crossings_per_exponent[k] for k in range(-6, 3)) == (
        2, 4, 6, 8, 10, 8, 6, 4, 2
    )

    first_twist = inverse(psi1) + (4,) + psi1
    second_twist = inverse(psi2) + (4, 3, 2, 1, 1, 2, 3, 4) + psi2
    witness = inverse(first_twist) + inverse(second_twist) + first_twist + second_twist
    reduced = reduce_word(witness)
    assert (len(witness), len(reduced)) == (122, 118)
    assert burau(reduced, 5) == burau_identity(5)
    initial = ((0, 1, 2), (0, 2, 1), (0, 2, 1), (0, 2, 1), (1, 0, 2))
    final = ((0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 1, 0), (1, 0, 2))
    assert initial != final == hurwitz(reduced, initial)
    print("Bigelow: 50 geometric crossings, zero pairing, exact B5 matrix identity, nontrivial Hurwitz action.")


# A switch is (large port, left small port, right small port), viewed on
# approach from the large rail. Each port is (rail number, end number).
# Peripheral rails 0–3 run clockwise from end 0 to end 1.
SWITCHES = (
    ((4, 0), (0, 0), (0, 1)), ((5, 0), (1, 0), (1, 1)),
    ((6, 0), (2, 0), (2, 1)), ((7, 0), (3, 0), (3, 1)),
    ((4, 1), (10, 0), (8, 0)), ((5, 1), (8, 1), (9, 0)),
    ((14, 0), (9, 1), (10, 1)), ((14, 1), (13, 0), (11, 0)),
    ((6, 1), (11, 1), (12, 0)), ((7, 1), (12, 1), (13, 1)),
)
PORTS = {port: (side, switch) for switch in SWITCHES for side, port in enumerate(switch)}

# Deck steps before and after an intersection, with 0 sign on peripheral
# loops that do not cross alpha. Upward crossings count positively.
EVENTS = {
    (0, 0): (0, -1, 1), (0, 1): (-1, 1, 0),
    (1, 0): (1, 1, 0), (1, 1): (0, -1, -1),
    (2, 0): (1, 0, 0), (2, 1): (-1, 0, 0),
    (3, 0): (1, 0, 0), (3, 1): (-1, 0, 0),
}


def follow(weights, state):
    (rail, departing_end), lane = state
    side, (large, left, right) = PORTS[rail, 1 - departing_end]
    if side == 0:
        left_count = weights[left[0]]
        if lane < left_count:
            return left, lane
        return right, lane - left_count
    return large, lane + (weights[right[0]] if side == 1 else 0)


def boundary_path(weights):
    """Follow the component touching the middle of the third puncture cap."""
    start = ((6, 0), weights[2])
    state = follow(weights, start)
    path = [start]
    lane_count = sum(weights)
    while state != start:
        assert len(path) < lane_count, "track did not close"
        path.append(state)
        state = follow(weights, state)
    return path


def arc_polynomial(weights, intersections):
    path = boundary_path(weights)
    if len(path) != sum(weights):
        return None  # Another component uses the remaining lanes.
    remote_cap = weights[3]
    end, = (
        index for index, (port, lane) in enumerate(path)
        if port == (7, 1) and lane in (remote_cap - 1, remote_cap)
    )
    level = 0
    reduced_terms = []
    for port, _ in path[:end]:
        before, sign, after = EVENTS.get(port, (0, 0, 0))
        level += before
        if sign:
            if reduced_terms and reduced_terms[-1] == (level, -sign):
                reduced_terms.pop()
            else:
                reduced_terms.append((level, sign))
        level += after
    assert len(reduced_terms) == intersections
    return coefficients(reduced_terms)


def track_weights(a, b, c, d, h):
    """Figure 5 switch conditions for a,b,c,d=w0,...,w3 and h=w14/2."""
    return (a, b, c, d, 2*a, 2*b, 2*c, 2*d, a+b-h, -a+b+h, a-b+h,
            c-d+h, c+d-h, -c+d+h, 2*h)


def eligible(parameters, intersections):
    a, b, c, d, h = parameters
    weights = track_weights(*parameters)
    return (
        min(weights) >= 0 and gcd(a, b, c, d) == 1
        and (a+b)//2 - min(b, weights[8]) == intersections
        and d < h
        and (b+h < a+c or b < c)
        and (a+c < b+h or a+c < 2*h or a+b+c < 3*h or b+c < 2*h)
        and c < h and b+d < a+h and d < a
        and (a+b < d+h or b < d)
    )


def representative_weights(intersections):
    """Enumerate the three possible zero-weight rails in Section 4."""
    twice = 2 * intersections
    odds = range(1, twice, 2)
    # (I) w8 = 0, so h = a+b = 2*intersections.
    for a, c, d in product(range(2, twice + 1, 2), odds, odds):
        yield a, twice-a, c, d, twice
    # (II) w9 = 0, so h = a-b = 2*intersections, and T4 forces b < d.
    for c, d in product(odds, repeat=2):
        for b in range(0, d, 2):
            yield b+twice, b, c, d, twice
    # (III) w12 = 0, so h = c+d. Split on which term is min(w1,w8).
    for c, d in product(odds, repeat=2):
        h = c+d
        for b in range(0, d, 2):
            if b+twice >= h:
                yield b+twice, b, c, d, h
        total = 2*h-twice
        for a in range(2, min(h, total+1), 2):
            yield a, total-a, c, d, h


PUBLISHED_MINIMA = {
    2: (2, 5), 4: (4, 37), 6: (6, 115), 8: (6, 20), 10: (8, 86),
    12: (8, 30), 14: (8, 18), 16: (8, 24), 18: (8, 6), 20: (8, 24),
    22: (6, 6), 24: (8, 18), 26: (8, 12), 28: (8, 24), 30: (8, 6),
    32: (8, 12), 34: (8, 18), 36: (10, 36), 38: (8, 6), 40: (8, 18), 42: (10, 24),
}


def search_level(intersections, parameter_sets, *, exhaustive=False):
    eligible_count = 0
    no_second_rail = 0
    first_and_last_zero = 0
    second_and_last_zero = 0
    norms = Counter()
    for parameters in sorted(set(parameter_sets)):
        if not eligible(parameters, intersections):
            continue
        eligible_count += 1
        weights = track_weights(*parameters)
        polynomial = arc_polynomial(weights, intersections)
        if polynomial is None:
            continue
        if parameters[1] == 0:
            no_second_rail += 1
            assert weights[8] == weights[12] == 0
        first_case = weights[8] == weights[12] == 0
        second_case = weights[9] == weights[12] == 0
        if first_case or second_case:
            a, b, c, _, h = parameters
            if first_case:
                first_and_last_zero += 1
                assert gcd(a + c, h) == 1
            if second_case:
                second_and_last_zero += 1
                assert gcd(b + c, h) == 1
            at_negative_one = sum(
                -coefficient if exponent % 2 else coefficient
                for exponent, coefficient in polynomial.items()
            )
            assert abs(at_negative_one) == intersections
        norms[sum(map(abs, polynomial.values()))] += 1
        if not polynomial:
            print("ZERO", intersections, parameters, flush=True)
    if exhaustive:
        circumference = 2 * intersections
        totient = sum(gcd(c, circumference) == 1 for c in range(circumference))
        assert no_second_rail == totient
        assert first_and_last_zero == second_and_last_zero == (intersections + 1) * totient // 2
    best = min(norms)
    summary = (eligible_count, sum(norms.values()), best, norms[best], norms[0])
    print(intersections, *summary, flush=True)
    return summary


def search_extension():
    """Probe nearby tracks of the low-norm family in Example 5.3."""
    print("Sample past 2000: crossings, eligible weights, arcs, minimum, multiplicity, zeros")
    offsets = (-2, 0, 2)
    for member in (326, 327, 350, 500, 600):
        a, b = 22 + 2*member, 74 + 10*member
        c, d = 89 + 12*member, 21 + 2*member
        h = a+b
        candidates = ((a+x, b-x, c+y, d+z, h) for x, y, z in product(offsets, repeat=3))
        search_level(h//2, candidates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=20, help="maximum intersections for the exhaustive prefix")
    parser.add_argument("--extension", action="store_true", help="also sample weights past the published bound")
    args = parser.parse_args()
    if args.bound < 2:
        parser.error("--bound must be at least 2")
    bigelow()
    print("D4 prefix: crossings, eligible weights, arcs, minimum, multiplicity, zeros")
    for intersections in range(2, args.bound + 1, 2):
        _, _, minimum, multiplicity, _ = search_level(
            intersections, representative_weights(intersections), exhaustive=True
        )
        if intersections in PUBLISHED_MINIMA:
            assert (minimum, multiplicity) == PUBLISHED_MINIMA[intersections]
    if args.extension:
        search_extension()


if __name__ == "__main__":
    main()
