"""Compare area-normalized Laurent rows with the reference projective sieve."""

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

reference = run_path(str(Path(__file__).with_name("fold-projective-row.py")))


def exponent_area(word):
    x = y = area = 0
    for letter in word:
        if abs(letter) == 1:
            x += letter
        else:
            y += letter // 2
            area += x * (letter // 2)
    return x, y, area


def calibrate(path, radius):
    buckets = defaultdict(list)
    for word in reference["words"](radius):
        x, y, area = exponent_area(word)
        row = reference["row"](word)
        normalized = tuple(tuple(sorted((k + 4 * area, c) for k, c in poly.items())) for poly in row)
        buckets[x, y, normalized].append(word)
    normalized_pairs = {
        frozenset(pair)
        for bucket in buckets.values()
        for pair in combinations(bucket, 2)
    }
    emitted = {
        frozenset(pair) for pair in reference["read_pairs"](path)
    }
    assert normalized_pairs == emitted
    reference["calibrate"](path, radius, len(normalized_pairs))
    print(f"Area-normalized exact Laurent rows agree for all {len(emitted)} projective pairs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("--radius", type=int, default=6)
    args = parser.parse_args()
    calibrate(args.pairs, args.radius)
