"""Check the leading term of separated eligible runs by Artin multiplication."""

from itertools import groupby, product
from pathlib import Path
from random import Random
from runpy import run_path

here = Path(__file__).resolve().parent
source = run_path(str(here / "fold-alternating-isolated-power.py"))
pairing, original_word = source["pairing"], source["original_word"]


def add_leading(left, right):
    if right[0] > left[0]:
        left, right = right, left
    weight, leading, subleading = left
    difference = weight - right[0]
    if difference == 0:
        return weight, leading + right[1], subleading + right[2]
    if difference == 1:
        return weight, leading, subleading + right[1]
    return left


def run_terms(exponents):
    previous = current = (0, 1, 0)
    for u in exponents:
        weight, leading, subleading = previous
        selected = (weight + u - 2, -leading, 2 * leading - subleading)
        previous, current = current, add_leading(current, selected)
    return current


def prediction(powers):
    interior = range(1, len(powers) - 1)
    components = {}
    losses = []
    degree = sum(2 + max(-u, 0) for u in powers)
    magnitude = 1
    for eligible, group in groupby(interior, key=lambda i: powers[i] >= 2):
        if not eligible:
            continue
        positions = tuple(group)
        weight, leading, subleading = run_terms(powers[i] for i in positions)
        assert leading or subleading
        loss = int(leading == 0)
        for i in positions:
            components[i] = len(losses)
        losses.append(loss)
        degree += weight - loss
        magnitude *= abs(leading or subleading)

    def adjacent_loss(position):
        nearby = {components[i] for i in (position - 1, position + 1) if i in components}
        return sum(losses[component] for component in nearby)

    for i in interior:
        u = powers[i]
        if u < 2:
            assert adjacent_loss(i) < 2 - u + max(-u, 0)
        if 1 < i < len(powers) - 2:
            assert adjacent_loss(i) < 4 + abs(u)
    return degree, magnitude


def check(powers):
    degree, magnitude = prediction(powers)
    exact = pairing(original_word(powers), 1)
    # The original frame adds the factor -(1+t).
    assert max(exact) == degree + 1
    assert abs(exact[degree + 1]) == magnitude
    reflected = pairing(original_word([-u for u in powers]), 1)
    assert min(reflected) == -degree
    assert abs(reflected[-degree]) == magnitude


def fixtures():
    rng = Random(487)
    for _ in range(130):
        powers = [rng.choice((-3, 1, 4))]
        for _ in range(rng.randrange(3, 11)):
            length = rng.randrange(1, 5)
            if rng.randrange(4) == 0:
                length = rng.randrange(5, 29)
                run = [rng.choice((2, 2, 3, 4))] * length
            else:
                run = [rng.randrange(2, 8) for _ in range(length)]
            powers.extend(run)
            powers.append(rng.randrange(-5, 0))
        if len(powers) % 2 == 0:
            powers.append(-1)
        powers.append(rng.choice((-4, -1, 1, 3)))
        yield powers

    for n in range(1, 40):
        run = [2] * n
        powers = [1, *run, -1, 1, -1, *run, -2, -3]
        yield powers


if __name__ == "__main__":
    for size in range(1, 5):
        for exponents in product(range(2, 9), repeat=size):
            assert any(run_terms(exponents)[1:])
    for size in range(1, 361):
        weight, leading, subleading = run_terms([2] * size)
        assert weight == 0
        if size % 3 == 1:
            k = (size - 1) // 3
            assert leading == 0 and subleading == 2 * (-1)**k * (k + 1)
        else:
            assert leading

    checked = 0
    for powers in fixtures():
        check(powers)
        checked += 2
    print(f"Verified leading coefficients on {checked} original Artin products.")
