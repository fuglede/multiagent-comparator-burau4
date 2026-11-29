"""Check the balanced reflection basis and the cyclic leading coefficient."""

from collections import Counter
from functools import reduce
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

arith = run_path(str(Path(__file__).with_name("modular-witnesses.py")))
multiply = arith["multiply"]
identity = arith["IDENTITY"]
zero, one = {}, {0: 1}


def add(*polynomials):
    coefficients = Counter()
    for f in polynomials:
        coefficients.update(f)
    return {k: v for k, v in coefficients.items() if v}


def neg(f):
    return {k: -v for k, v in f.items()}


def bar(f):
    return {-k: v for k, v in f.items()}


def times(f, g):
    return arith["dot"]((f,), (g,))


# Specialize to t = -y^3, an injective change of Laurent variable.
t = {3: -1}
s = add(t, bar(t))
p = add(s, neg(one))
q = add(one, neg(t))
source = (
    ((zero, one, zero), (one, zero, zero), (zero, zero, one)),
    ((zero, neg(bar(t)), zero), (neg(t), zero, zero), (zero, zero, one)),
    ((one, zero, zero), (zero, p, times(s, bar(q))), (zero, q, neg(p))),
)
a, b = {1: 1, -2: 1}, {2: 1, -1: 1}
basis = ((one, {-2: 1}, zero), ({0: -1}, {1: -1}, neg(b)), (zero, zero, {2: 1}))


def root_matrix(color):
    return tuple(tuple(
        identity[i][j] if i != color else
        neg(one) if j == i else neg(a) if j == (i+1) % 3 else neg(b)
        for j in range(3)) for i in range(3))


matrices = tuple(root_matrix(i) for i in range(3))


def trace(word, generators=matrices):
    M = reduce(multiply, (generators[i] for i in word), identity)
    return add(*(M[i][i] for i in range(3)))


def cyclic_word(distances):
    word = [0]
    for distance in distances[:-1]:
        word.append((word[-1] + distance) % 3)
    return tuple(word)


def short_runs(distances):
    for i, step in enumerate(distances):
        if step != 1 or distances[i-1] == 1:
            continue
        length = 1
        while distances[(i+length) % len(distances)] == 1:
            length += 1
        yield length


def leading(distances):
    n = len(distances)
    if all(step == 1 for step in distances):
        # At an odd length closing a color cycle, the value for the cycle is -2.
        assert n % 6 == 3
        return 2
    path_values = (1, 0, -1, -1, 0, 1)
    value = -1
    for length in short_runs(distances):
        value *= path_values[(length-1) % 6]
    return value


def partial_conjugation(word, fixed, moved):
    reduced = []
    for letter in word:
        for x in (fixed, moved, fixed) if letter == moved else (letter,):
            if reduced and reduced[-1] == x:
                reduced.pop()
            else:
                reduced.append(x)
    first, last = 0, len(reduced)-1
    while first < last and reduced[first] == reduced[last]:
        first += 1
        last -= 1
    return tuple(reduced[first:last+1])


def centered_moments(word):
    labels = []
    height = 0
    for j, color in enumerate(word):
        sign = (-1) ** (j % 2)
        if color == 1:
            labels.append((height, sign))
        elif color == 2:
            height -= sign
    return tuple(sum(m * (2*h-height)**k for h, m in labels) for k in (1, 3))


def check_combined_obstruction():
    word = tuple(map(int, "010101201210210102102"))
    frontier = {word}
    moves = tuple(permutations(range(3), 2))
    for depth in range(3):
        for image in frontier:
            distances = tuple((b-a) % 3 for a, b in zip(image, image[1:] + image[:1]))
            assert leading(distances) == leading(tuple(3-d for d in distances)) == 0
            for colors in permutations(range(3)):
                assert centered_moments(tuple(colors[c] for c in image)) == (0, 0)
        if depth < 2:
            frontier = {partial_conjugation(image, i, j) for image in frontier for i, j in moves}
    polynomial = trace(word)
    assert min(polynomial) == -27 and max(polynomial) == 27
    assert polynomial[-27] == 1 and polynomial[27] == -1
    assert polynomial == trace(word, source) and polynomial != one


def check():
    for normal, root in zip(source, matrices):
        assert multiply(normal, basis) == multiply(basis, root)

    checked = 0
    for length in range(3, 16, 2):
        for distances in product((1, 2), repeat=length):
            if sum(distances) % 3 or distances != min(
                distances[i:]+distances[:i] for i in range(length)
            ):
                continue
            word = cyclic_word(distances)
            exact = trace(word)
            assert max(exact, default=0) <= sum(distances)
            assert exact.get(sum(distances), 0) == leading(distances)
            if length <= 11:
                assert exact == trace(word, source)
                assert trace(partial_conjugation(word, 0, 1)) == bar(exact)
            checked += 1

    fixture = tuple(map(int, "01202010121"))
    distances = tuple((fixture[(i+1) % len(fixture)]-fixture[i]) % 3 for i in range(len(fixture)))
    assert leading(distances) == leading(tuple(3-d for d in distances)) == 0
    assert all(len(partial_conjugation(fixture, i, j)) >= len(fixture)
               for i, j in product(range(3), repeat=2) if i != j)
    assert trace(fixture) != one
    check_combined_obstruction()
    print(f"Checked {checked} odd necklaces and the length-11 and length-21 fixtures.")


if __name__ == "__main__":
    check()
