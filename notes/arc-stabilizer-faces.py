"""Read complementary faces from the train-track order of arc crossings."""

from collections import Counter
from pathlib import Path
from runpy import run_path
import sys

SOURCE = run_path(str(Path(__file__).with_name("arc-pair-search.py")))


def crossings(parameters, intersections):
    weights = SOURCE["track_weights"](*parameters)
    path = SOURCE["boundary_path"](weights)
    if len(path) != sum(weights):
        return None
    end, = (index for index, (port, lane) in enumerate(path)
            if port == (7, 1) and lane in (weights[3] - 1, weights[3]))
    level = 0
    reduced = []
    for port, lane in path[:end]:
        before, sign, after = SOURCE["EVENTS"].get(port, (0, 0, 0))
        level += before
        if sign:
            rail = port[0]
            left_index = lane if sign == 1 else weights[rail] - 1 - lane
            crossing = (rail, left_index, level, sign)
            if reduced and reduced[-1][2:] == (level, -sign):
                reduced.pop()
            else:
                reduced.append(crossing)
        level += after
    assert len(reduced) == intersections
    assert len({(rail, index) for rail, index, _, _ in reduced}) == intersections
    return reduced


def face_data(terms):
    n = len(terms)
    endpoints = n, n + 1, n + 2, n + 3
    alpha = (endpoints[0], *sorted(range(n), key=lambda i: terms[i][:2]), endpoints[1])
    beta = (endpoints[2], *range(n), endpoints[3])
    rotations = {vertex: (0, 1, 2, 3) if terms[vertex][-1] == 1 else (0, 3, 2, 1)
                 for vertex in range(n)}
    rotations.update({endpoints[0]: (0,), endpoints[1]: (2,),
                      endpoints[2]: (1,), endpoints[3]: (3,)})
    opposite = {}
    for vertices, forward, backward in ((alpha, 0, 2), (beta, 1, 3)):
        for start, end in zip(vertices, vertices[1:]):
            opposite[start, forward] = end, backward
            opposite[end, backward] = start, forward
    faces = {}
    count = 0
    for initial in opposite:
        if initial in faces:
            continue
        current = initial
        while current not in faces:
            faces[current] = count
            vertex, direction = opposite[current]
            outgoing = rotations[vertex]
            current = vertex, outgoing[(outgoing.index(direction) + 1) % len(outgoing)]
        assert current == initial
        count += 1
    assert count == n, (count, n, terms)
    leaves = tuple(faces[point, rotations[point][0]] for point in endpoints)
    left_rail = [point for point in alpha[1:-1] if terms[point][0] == 0]
    before_gap = left_rail[-1] if left_rail else endpoints[0]
    exterior = faces[before_gap, 0]
    adjacency = {(faces[dart], faces[twin]) for dart, twin in opposite.items()}
    return leaves, exterior, adjacency


def face_count(terms):
    return face_data(terms)[0]


def main(bound):
    counts = Counter()
    cases = Counter()
    for n in range(2, bound + 1, 2):
        for params in set(SOURCE["representative_weights"](n)):
            if not SOURCE["eligible"](params, n):
                continue
            terms = crossings(params, n)
            if terms is None:
                continue
            faces = face_count(terms)
            poly = SOURCE["coefficients"]((level, sign) for _, _, level, sign in terms)
            balanced = sum(c * (-1 if k % 2 else 1) for k, c in poly.items()) == 0
            a, b, c, d, h = params
            maximal = c == d == h - 1
            shared = faces[2] == faces[3]
            cases[balanced, maximal, shared] += 1
            if shared:
                counts[n] += 1
            if shared != maximal and cases[balanced, maximal, shared] <= 3:
                print("different", n, params, balanced, maximal, shared, faces, flush=True)
    print("Columns are balance at minus one, widest right band, and shared face.")
    print("Cases", dict(sorted(cases.items())))
    print("Shared face by intersection count", dict(sorted(counts.items())))
    if bound == 20:
        assert cases == {
            (False, False, False): 12_530,
            (True, False, False): 737,
            (True, True, True): 45,
        }


if __name__ == "__main__":
    main(int(sys.argv[1]))
