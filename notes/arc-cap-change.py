"""Replay a tripod pairing on the dual tree and by weighted Artin products."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from runpy import run_path

axis = run_path(str(Path(__file__).with_name('arc-axis-ribbons.py')))
ribbon, transport = (axis[name] for name in ('ribbon', 'transport'))
add, neg, mul, one = (transport[name] for name in ('add', 'neg', 'mul', 'one'))


def tripod(lengths, start):
    a, b, c = lengths
    boundaries = (0, 2*a, 2*(a+b), 2*(a+b+c))
    circumference = boundaries[-1]

    def opposite(token):
        position = (token-start) % circumference
        for left, right in zip(boundaries, boundaries[1:]):
            if left <= position < right:
                return (start+left+right-1-position) % circumference
        raise AssertionError(position)

    return axis['trace_matching'](circumference, opposite)


def face_tree(order, signs):
    _, faces = ribbon['face_cycles'](order, signs, shared_terminal=True)
    face_of = {dart: i for i, face in enumerate(faces) for dart in face}
    dual = [[] for _ in faces]
    for edge in range(len(order)+1):
        left, right = face_of[f'A{edge}-'], face_of[f'A{edge}+']
        dual[right].append((left, edge, 1))
        dual[left].append((right, edge, -1))
    endpoints = (face_of['G0-'], face_of[f'G{len(order)}+'])
    leaves = tuple(i for i, adjacent in enumerate(dual) if len(adjacent) == 1)
    center, = (i for i, adjacent in enumerate(dual) if len(adjacent) == 3)
    return axis['routes_to_faces'](dual, center), (*endpoints, *leaves)


def weighted_degrees(routes, marks, weights, crossings):
    steps = [0] * (crossings+1)
    for mark, weight in zip(marks, weights):
        for edge, sign in routes[mark]:
            steps[edge] += weight*sign
    degree = 0
    for step in steps:
        degree += step
        yield degree


def weighted_pairing(routes, marks, weights, signs):
    degrees = tuple(weighted_degrees(routes, marks, weights, len(signs)))
    start_factor, end_factor = ({0: 1, weight: -1} for weight in weights[:2])
    interiors = Counter()
    for degree, sign in zip(degrees, signs):
        interiors[degree] += sign
    return add(end_factor, mul(start_factor, {degrees[-1]: 1}),
               mul(mul(start_factor, end_factor), dict(interiors)))


def fox_columns(word, weights):
    """Use the twisted Fox matrices, transporting the weights at each step."""
    columns = [tuple(dict(one) if i == j else {} for i in range(4)) for j in range(4)]
    original = tuple(weights)
    weights = list(original)
    for letter in word:
        index = abs(letter)-1
        left, right = columns[index:index+2]
        a, b = weights[index:index+2]
        if letter > 0:
            columns[index] = tuple(add(mul(add(one, {b: -1}), x), mul({a: 1}, y))
                                   for x, y in zip(left, right))
            columns[index+1] = left
        else:
            columns[index] = right
            columns[index+1] = tuple(mul({-b: 1}, add(x, mul(add({a: 1}, {0: -1}), y)))
                                     for x, y in zip(left, right))
        weights[index:index+2] = (b, a)
    assert tuple(weights) == original
    return tuple(columns)


def weighted_artin(word, weights):
    columns = fox_columns(word, weights)
    a, b = weights[1:3]
    left, right = columns[1:3]
    def coordinate(i):
        return add(mul(add({b: 1}, {0: -1}), left[i]), mul(add(one, {a: -1}), right[i]))
    return add(coordinate(2), neg(mul({a: 1}, coordinate(1))))


def leaf_pairings(order, signs, routes, marks):
    for cap in range(2, 5):
        weights = [1]*5
        weights[cap] = -4
        degrees = tuple(weighted_degrees(routes, marks, weights, len(signs)))
        steps = tuple(b-a for a, b in zip((0, *degrees), degrees))
        yield axis['pairing_from_steps'](steps, signs)


def delete_strand(word, removed):
    labels = list(range(4))
    projected = []
    for letter in reversed(word):
        i = abs(letter)-1
        left, right = labels[i:i+2]
        if removed not in (left, right):
            index = i if labels.index(removed) < i else i+1
            projected.append(index if letter > 0 else -index)
        labels[i:i+2] = (right, left)
    assert labels == list(range(4))
    return transport['reduce_word'](reversed(projected))


def validate(lengths, start):
    order, signs = tripod(lengths, start)
    routes, marks = face_tree(order, signs)
    first_leaf, second_leaf, cap = marks[2:]
    key = (order, signs, first_leaf, second_leaf, cap)
    word = axis['check_model'](key, tuple(leaf_pairings(order, signs, routes, marks))[2])
    for k, weights in enumerate(([-4, 1, 1, 1, 1], [1, -4, 1, 1, 1], [1, 1, -4, 1, 1],
                                 [1, 1, 1, -4, 1], [1, 1, 1, 1, -4])):
        prediction = weighted_pairing(routes, marks, weights, signs)
        expected = weighted_artin(word, [weights[i] for i in (2, 0, 1, 3)])
        normalized = ribbon['normalized']
        assert normalized(prediction) == normalized(expected), (k, lengths, start, prediction, expected, word)
        print('cap', k, 'support', (min(prediction), max(prediction)), 'terms', len(prediction))
    ends = tuple(sum(sign for _, sign in routes[i]) for i in marks)
    print('weighted comparisons', len(word), 'Artin letters', 'windings', ends, 'crossing sum', sum(signs), flush=True)
    deletion = delete_strand(word, 1)
    print('first endpoint deletion', 'trivial' if transport['burau'](deletion) == transport['burau'](())
          else 'nontrivial', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('lengths', type=int, nargs=3)
    parser.add_argument('start', type=int)
    args = parser.parse_args()
    validate(args.lengths, args.start)
