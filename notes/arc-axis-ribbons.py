"""Search the exact pairings of two arcs with the same marked endpoints."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path
from runpy import run_path

notes = Path(__file__).resolve().parent
models = run_path(str(notes / 'arc-ribbon-models.py'))
matchings = run_path(str(notes / 'arc-ribbon-matchings.py'))
ribbon, transport = models['ribbon'], models['transport']


def trace_matching(circumference, opposite):
    terminal = circumference // 2
    position, arrivals = 0, []
    while True:
        arrival = opposite(position)
        if arrival == terminal:
            break
        arrivals.append(arrival)
        position = circumference - arrival
    if len(arrivals) + 1 != terminal:
        return None
    order = [None] * (terminal - 1)
    signs = []
    for crossing, token in enumerate(arrivals):
        order[min(token, circumference-token)-1] = crossing
        signs.append(1 if token < terminal else -1)
    assert None not in order
    return tuple(order), tuple(signs)


def stack_orders(crossings):
    """Generate the matchings whose dual trees are paths or tripods."""
    pairs = crossings + 1
    circumference = 2 * pairs
    for reflection in range(1, circumference, 2):
        if result := trace_matching(circumference, lambda i: (reflection-i) % circumference):
            yield *result, 2

    for first in range(1, pairs-1):
        first_end = 2 * first
        for second in range(1, pairs-first):
            second_end = first_end + 2 * second
            # Place the first block at the smallest of the three boundaries.
            for offset in range(circumference-second_end):
                def reflect(token):
                    position = (token-offset) % circumference
                    if position < first_end:
                        other = first_end-1-position
                    elif position < second_end:
                        other = first_end+second_end-1-position
                    else:
                        other = second_end+circumference-1-position
                    return (other+offset) % circumference

                if result := trace_matching(circumference, reflect):
                    yield *result, 3


def calibrate_stacks(crossings, obtained):
    pairs = crossings + 1
    circumference = 2 * pairs
    expected = set()
    for edges in matchings['sparse_matchings'](pairs, 3):
        leaves = sum(int(j == i+1) + int(i == 0 and j == circumference-1) for i, j in edges)
        if leaves > 3:
            continue
        opposite = {a: b for i, j in edges for a, b in ((i, j), (j, i))}
        if result := trace_matching(circumference, opposite.__getitem__):
            expected.add((*result, leaves))
    assert len(obtained) == len(expected) and set(obtained) == expected


def routes_to_faces(dual, exterior):
    routes, queue = {exterior: ()}, [exterior]
    for face in queue:
        for neighbor, edge, sign in dual[face]:
            if neighbor not in routes:
                routes[neighbor] = (*routes[face], (edge, sign))
                queue.append(neighbor)
    assert len(routes) == len(dual)
    return routes


def placements(size, required):
    if len(required) == 2:
        yield tuple(sorted(required))
    elif len(required) == 1:
        first, = required
        for second in range(size):
            yield tuple(sorted((first, second)))
    else:
        yield from combinations_with_replacement(range(size), 2)


def pairing(routes, marks, signs):
    increments = [0] * (len(signs)+1)
    for face in marks:
        for edge, sign in routes[face]:
            increments[edge] += sign
    return pairing_from_steps(increments, signs)


def pairing_from_steps(increments, signs):
    degree = 0
    polynomial = Counter({0: 1})
    for change, sign in zip(increments, signs):
        degree += change
        polynomial[degree] += sign
        polynomial[degree+1] -= sign
    polynomial[degree+increments[-1]] += 1
    return {d: c for d, c in polynomial.items() if c}


def circular_steps(pairs, reflection, gap, depths):
    circumference = 2 * pairs
    for step in range(pairs):
        token = (-step*reflection-gap) % circumference
        depth = min(token, circumference-1-token)
        mass = sum(depth < mark for mark in depths)
        yield mass if token >= pairs else -mass


def diagrams(crossings, calibrating):
    orders = tuple(stack_orders(crossings))
    if crossings <= 12:
        calibrate_stacks(crossings, orders)
    for order, signs, leaves in orders:
        _, faces = ribbon['face_cycles'](order, signs, shared_terminal=True)
        bigons = {i for i, cycle in enumerate(faces) if len(cycle) == 2}
        assert len(faces) == crossings+2 and len(bigons) == leaves
        incident = {dart: i for i, face in enumerate(faces) for dart in face}
        dual = [[] for _ in faces]
        for edge in range(crossings+1):
            left, right = incident[f'A{edge}-'], incident[f'A{edge}+']
            dual[right].append((left, edge, 1))
            dual[left].append((right, edge, -1))
        endpoint_faces = (incident['G0-'], incident[f'G{crossings}+'])
        exteriors = range(len(faces)) if calibrating else sorted(bigons)
        for exterior in exteriors:
            required = bigons - {exterior}
            if len(required) > 2:
                continue
            routes = routes_to_faces(dual, exterior)
            for first, last in placements(len(faces), required):
                if not calibrating and exterior in (first, last):
                    continue
                key = (order, signs, first, last, exterior)
                marks = (*endpoint_faces, first, last)
                polynomial = pairing(routes, marks, signs)
                if leaves == 2 and 0 < crossings <= 12 and exterior in bigons:
                    pairs = crossings + 1
                    reflection = ((order.index(0)+1)*signs[0]) % (2*pairs)
                    middle = (reflection+1) // 2
                    depths = tuple(len(routes[face]) for face in marks)
                    assert any(polynomial == pairing_from_steps(
                        tuple(circular_steps(pairs, reflection, gap, depths)), signs)
                        for gap in (middle, middle+pairs))
                yield key, polynomial


def point_push(key):
    order, signs, first, last, exterior = key
    size = len(order)
    if size:
        source, target, initial_chords, terminal = models['boundary'](order, signs)
        chords = (*initial_chords, (terminal, (1, 0)))
    else:
        source, target, _, _ = models['boundary']((0,), (1,))
        chords = (((-1, 0), (1, 0)),)
    _, faces = ribbon['face_cycles'](order, signs, shared_terminal=True)

    def samples(face):
        return models['face_points'](faces[face], source, chords, ((0, 0), (1, 0)))

    cap = next(samples(exterior))
    standard = ((-3, 0), (0, 0), (size+1, 0), (size+4, 0))
    forbidden = {x for x, _ in standard}
    for left, right in product(samples(first), samples(last)):
        if len({left, right, cap}) != 3:
            continue
        pieces = models['subdivide_annulus'](source, target, cap, chords, (left, right))
        placed_left, placed_right = (models['map_point'](p, pieces) for p in (left, right))
        if placed_left[1] and placed_right[1] and len({placed_left[0], placed_right[0]}-forbidden) == 2:
            break
    else:
        raise ValueError('could not place the two remaining punctures')

    p1, p2, p3, p4 = standard
    obstacle = (p2, p3)
    move_left = models['motion_outside'](p1, placed_left, obstacle, (p2, p3, p4))
    move_right = models['motion_outside'](p4, placed_right, obstacle, (placed_left, p2, p3))
    quarter = Fraction(1, 4)
    drag = [p3, (quarter, 0), (0, quarter), (-quarter, 0)]
    for chord in chords:
        drag.extend(models['map_segment'](*chord, pieces))
    drag.append(p3)
    motions = ((0, move_left), (3, move_right), (2, tuple(drag)),
               (3, move_right[::-1]), (0, move_left[::-1]))
    return models['points_to_braid'](standard, motions)


def axis_pair(polynomial):
    return len(polynomial) == 2 and set(polynomial.values()) == {1} and max(polynomial)-min(polynomial) == 1


def check_model(key, polynomial):
    word = point_push(key)
    a, b, c = (row[1] for row in transport['burau'](word))
    add, neg, mul, t, one = (transport[n] for n in ('add', 'neg', 'mul', 't', 'one'))
    exact = add(mul(a, t), neg(mul(add(t, one), b)), c)
    assert ribbon['normalized'](polynomial) == ribbon['normalized'](exact), (key, word)
    assert axis_pair(polynomial) == (not a and not c)
    return word


def search(crossings):
    counts = Counter()
    calibrating = crossings <= 4
    for key, polynomial in diagrams(crossings, calibrating):
        counts['placements'] += 1
        if calibrating:
            check_model(key, polynomial)
            counts['direct Artin comparisons'] += 1
        if ribbon['minus_one'](polynomial):
            counts['capped slope exclusions'] += 1
        elif axis_pair(polynomial):
            counts['axis pairs'] += 1
            word = check_model(key, polynomial)
            quotient = transport['reduce_word'](word + (2,) + transport['inverse'](word) + (-2,))
            transport['check_kernel'](quotient)
    print('finished', crossings, dict(counts), flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('minimum', type=int)
    parser.add_argument('maximum', type=int)
    args = parser.parse_args()
    if not 0 <= args.minimum <= args.maximum:
        parser.error('Require 0 <= MINIMUM <= MAXIMUM.')
    for crossings in range(args.minimum, args.maximum+1):
        search(crossings)


if __name__ == '__main__':
    main()
