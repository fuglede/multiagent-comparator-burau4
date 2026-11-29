"""Replay the two-crossing joining arc classification and exact transports."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

notes = Path(__file__).resolve().parent
cabled = run_path(str(notes / 'arc-cabled-transport.py'))
add, neg, mul, norm, burau = (cabled[name] for name in ('add', 'neg', 'mul', 'norm', 'burau'))
one, t, u = (cabled[name] for name in ('one', 't', 'u'))
s = add(t, u)
short_start = ((0, 0), (-3, -1), (-3, 4), (6, 4), (6, 0))
long_start = ((0, 0), (-3, -1), (-3, 5), (11, 5), (11, -1), (9, -1), (9, 3), (6, 3), (6, 0))
outer_loop = ((6, -2), (12, -2), (12, 6), (-4, 6), (-4, -2), (2, -2), (2, 0))
tail = ((2, 1), (-2, 1), (-2, 0))


def face_cycles(order, signs, shared_terminal=False):
    size = len(order)
    terminal = size if shared_terminal else size+1
    alpha, gamma = tuple(range(-1, size+1)), (-1, *order, terminal)
    endpoints = {path + str(i): (a, b) for path, vertices in (('A', alpha), ('G', gamma))
                 for i, (a, b) in enumerate(zip(vertices, vertices[1:]))}
    rotations = {}
    for vertex in range(-1, terminal+1):
        incoming = [edge+'-' for edge, (_, b) in endpoints.items() if b == vertex]
        outgoing = [edge+'+' for edge, (a, _) in endpoints.items() if a == vertex]
        if 0 <= vertex < size:
            a, b = outgoing
            c, d = incoming
            rotations[vertex] = (a, b, c, d) if signs[vertex] == 1 else (a, d, c, b)
        else:
            rotations[vertex] = tuple(incoming + outgoing)
    following = {a: b for cycle in rotations.values() for a, b in zip(cycle, cycle[1:] + cycle[:1])}
    remaining, faces = set(following), []
    while remaining:
        first = dart = min(remaining)
        face = []
        while dart in remaining:
            remaining.remove(dart)
            face.append(dart)
            twin = dart[:-1] + ('-' if dart[-1] == '+' else '+')
            dart = following[twin]
        assert dart == first
        faces.append(tuple(face))
    return tuple(endpoints), faces


def crossing_degrees(edges, faces, order, fourth, exterior):
    face_of = {dart: i for i, face in enumerate(faces) for dart in face}
    size = len(order)
    punctures = (face_of['G0-'], face_of[f'A{size}+'], face_of[f'G{size}+'], fourth)
    for i in range(size):
        increments = {f'A{j}': -1 for j in range(i+1)}
        increments.update({f'G{j}': 1 for j in range(order.index(i)+1)})
        winding = {exterior: 0}
        while len(winding) < len(faces):
            previous = len(winding)
            for edge in edges:
                left, right = face_of[edge+'-'], face_of[edge+'+']
                jump = increments.get(edge, 0)
                if left in winding and right in winding:
                    assert winding[left] - winding[right] == jump
                elif left in winding:
                    winding[right] = winding[left] - jump
                elif right in winding:
                    winding[left] = winding[right] + jump
            assert len(winding) > previous
        yield -sum(winding[face] for face in punctures)


def ribbons(size):
    orders = permutations(range(size))
    for order, signs in product(orders, product((1, -1), repeat=size)):
        edges, faces = face_cycles(order, signs)
        if len(faces) != size+1:
            continue
        bigons = {i for i, face in enumerate(faces) if len(face) == 2}
        for fourth, exterior in product(range(len(faces)), repeat=2):
            if not bigons.issubset({fourth, exterior}):
                continue
            degrees = crossing_degrees(edges, faces, order, fourth, exterior)
            crossing_part = add(*({degree: sign} for degree, sign in zip(degrees, signs)))
            k = add(one, mul(add(one, neg(t)), crossing_part))
            yield (order, signs, fourth, exterior), k


def orientation(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def on_segment(a, b, p):
    return all(min(x, y) <= z <= max(x, y) for x, y, z in zip(a, b, p))


def intersects(a, b, c, d):
    left, right = orientation(a, b, c), orientation(a, b, d)
    low, high = orientation(c, d, a), orientation(c, d, b)
    return (left*right < 0 and low*high < 0 or left == 0 and on_segment(a, b, c)
            or right == 0 and on_segment(a, b, d) or low == 0 and on_segment(c, d, a)
            or high == 0 and on_segment(c, d, b))


def point_push(vertices):
    segments = tuple(zip(vertices, vertices[1:]))
    for (i, segment), (j, other) in combinations(enumerate(segments), 2):
        assert j == i+1 or not intersects(*segment, *other)
    letters = []
    for (x0, y0), (x1, y1) in segments:
        cuts = (0, 8, 10) if x0 < x1 else (10, 8, 0)
        for cut in cuts:
            if not min(x0, x1) < cut < max(x0, x1):
                continue
            height = y0 + Fraction(cut-x0, x1-x0) * (y1-y0)
            assert height
            index = (0, 8, 10).index(cut)+1
            letters.append(-index if (x1-x0)*height > 0 else index)
    return cabled['reduce_word'](reversed(letters))


def normalized(poly):
    degree = min(poly)
    sign = 1 if poly[degree] > 0 else -1
    return cabled['shift'](poly, -degree, sign)


def minus_one(poly):
    return sum(value * (-1 if degree % 2 else 1) for degree, value in poly.items())


def model_words():
    double_twist = (-1,) + cabled['source']['last_three'] * 2
    short = point_push(short_start + outer_loop + tail)
    long = point_push(long_start + outer_loop + tail)
    positive = (
        (((0, 1), (1, 1), 2, 0), double_twist),
        (((1, 0), (1, -1), 1, 2), short),
        (((1, 0), (1, -1), 0, 2), long),
    )
    mirror = (((0, 1), (-1, -1), 2, 1), ((1, 0), (-1, 1), 0, 2), ((1, 0), (-1, 1), 1, 2))
    return dict((*positive, *((key, tuple(-letter for letter in word))
                              for key, (_, word) in zip(mirror, positive))))


def main():
    one_crossing = [k for _, k in ribbons(1) if abs(minus_one(k)) == 1]
    assert one_crossing == [{0: 1, 3: 1, 4: -1}, {0: 1, -3: 1, -4: -1}]
    models, counts, transports = model_words(), Counter(), Counter()
    for key, k in ribbons(2):
        counts['eligible ribbons'] += 1
        if abs(minus_one(k)) != 1:
            counts['capped slope exclusions'] += 1
            continue
        desired = cabled['divide_laurent'](add(one, s, neg(norm(k))), s)
        if desired is None or not cabled['norm_shapes'](tuple(sorted(desired.items()))):
            assert key not in models
            counts['norm exclusions'] += 1
            continue
        word = models.pop(key)
        reference = tuple(row[0] for row in burau(word))
        a, b, c = reference
        assert normalized(k) == normalized(add(a, neg(mul(add(one, u), b)), mul(u, c)))
        for target in cabled['candidate_axes'](reference):
            transports['candidate axes'] += 1
            for solution in cabled['transports'](reference, target, word, transports):
                transports['exact transports'] += 1
                first = cabled['carried_twist'](cabled['reduce_word'](solution + word))
                cabled['check_kernel'](cabled['reduce_word'](first + (3,) + cabled['inverse'](first) + (-3,)))
    assert not models
    assert counts == {'eligible ribbons': 24, 'capped slope exclusions': 16, 'norm exclusions': 2}
    assert transports == {'candidate axes': 6, 'matching half slopes': 4, 'exact transports': 4}
    print(dict(counts))
    print(dict(transports))


if __name__ == '__main__':
    main()
