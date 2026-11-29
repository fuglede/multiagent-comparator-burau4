"""Replay the exceptional-height derivative in the original Artin frame."""

from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path


arithmetic = run_path(str(Path(__file__).with_name("modular-witnesses.py")))
burau, inverse = arithmetic["burau"], arithmetic["inverse"]
a, b = (3, -1), (2, 3, -1, -2)


def power(word, exponent):
    return (word if exponent >= 0 else inverse(word)) * abs(exponent)


def verify(pivots):
    artin = tuple(letter for height, exponent in pivots for letter in
                  power(b, height) + power(a, exponent) + power(b, -height))
    entry = burau(artin)[2][0]
    assert sum(c * (-1 if d % 2 else 1) for d, c in entry.items()) == 0
    negative_derivative = sum(c * d * (-1 if d % 2 else 1) for d, c in entry.items())
    assert negative_derivative == 3 * sum(m * h * (h + 1) for h, m in pivots)


def main():
    cases = [((h, m),) for h, m in product(range(-4, 5), range(-3, 4))]
    random = Random(109)
    cases.extend(tuple((random.randrange(-4, 5), random.randrange(-3, 4)) for _ in range(n))
                 for n in range(2, 8) for _ in range(32))
    for pivots in cases:
        verify(pivots)
    print(f"Checked {len(cases)} original Artin derivative replays.")


if __name__ == "__main__":
    main()
