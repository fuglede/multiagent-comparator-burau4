"""Compare the Britton length test with direct shear commutators."""

from itertools import product

from pathlib import Path
from runpy import run_path

arithmetic = run_path(str(Path(__file__).with_name("fold-outer-pairing.py")))
RED = arithmetic["RED"]
candidate = arithmetic["candidate"]
pairing = arithmetic["pairing"]


def stable_length(word):
    """Count stable letters after reductions in <a,c,b | b^-1 a b = c>."""
    vertices = [()]
    edges = []
    for letter in word:
        if abs(letter) == 1:
            vertices[-1] = RED(vertices[-1] + (letter,))
            continue
        if edges and edges[-1] == -letter:
            source = 1 if edges[-1] < 0 else 2
            target = 3 - source
            middle = vertices[-1]
            if all(abs(symbol) == source for symbol in middle):
                vertices.pop()
                edges.pop()
                moved = tuple(target if symbol > 0 else -target for symbol in middle)
                vertices[-1] = RED(vertices[-1] + moved)
                continue
        edges.append(letter)
        vertices.append(())
    return len(edges)


def replay(radius, exact_radius):
    level = [()]
    checked = 0
    for depth in range(radius + 1):
        for word in level:
            for j, suffix in ((1, ()), (3, (2,))):
                hnn_length = stable_length(RED(word + suffix))
                trivial = not candidate(word, j)
                assert trivial == (hnn_length <= 1), (word, j, hnn_length)
                if depth <= exact_radius:
                    assert (not pairing(word, j)) == (hnn_length == 1), (word, j)
                checked += 1
        level = [word + (letter,) for word, letter in product(level, (1, -1, 2, -2))
                 if not word or word[-1] != -letter]
    return checked


if __name__ == "__main__":
    print(f"Checked {replay(10, 7):,} candidate and HNN lengths, with Laurent tests through 7.")
