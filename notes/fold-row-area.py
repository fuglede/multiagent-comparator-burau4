"""Compare area-normalized Laurent rows with the reference projective sieve."""

import argparse
from collections import Counter, defaultdict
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


def count_exponent_groups(radius):
    # Establish the peripheral prefix restrictions by direct word enumeration.
    # After the third letter all further restrictions are ordinary free reduction.
    prefix_depth = min(radius, 3)
    totals = Counter()
    frontier = Counter()
    for word in reference["words"](prefix_depth):
        if reference["canonical"](word) != word:
            continue
        x, y, _ = exponent_area(word)
        totals[x, y] += 1
        if len(word) == prefix_depth and word:
            frontier[x, y, word[-1]] += 1

    steps = {1: (1, 0), -1: (-1, 0), 2: (0, 1), -2: (0, -1)}
    for _ in range(prefix_depth, radius):
        following = Counter()
        for (x, y, last), count in frontier.items():
            for letter, (dx, dy) in steps.items():
                if letter != -last:
                    following[x+dx, y+dy, letter] += count
                    totals[x+dx, y+dy] += count
        frontier = following
    return totals


def verify_exponent_log(log, radius, pairs):
    expected = count_exponent_groups(radius)
    completed = set()
    count = first = both = 0
    lines = log.read_text().splitlines()
    for line in lines[:-1]:
        kind, x, y, visited, fingerprint, surviving, marker, progress, subtotal = line.split()
        assert kind == "exponents" and marker == "progress"
        group = int(x), int(y)
        assert group not in completed and int(visited) == expected[group] > 0, line
        assert 0 <= int(surviving) <= int(fingerprint), line
        completed.add(group)
        count += int(visited)
        first += int(fingerprint)
        both += int(surviving)
        assert progress == f"{len(completed)}/{len(expected)}" and int(subtotal) == count, line

    assert completed == expected.keys()
    assert count == expected.total()
    assert lines[-1] == f"total {count} {first} {both}"
    assert sum(1 for _ in reference["read_pairs"](pairs)) == both
    print(f"Matched all {len(expected):,} exponent groups at radius {radius}. "
          f"Screened {count:,} rows with {first:,} fingerprint pairs and {both:,} two-field pairs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("--radius", type=int, default=6)
    parser.add_argument("--census", type=Path,
                        help="verify a completed canonical exponent-group census")
    args = parser.parse_args()
    if args.census is not None:
        verify_exponent_log(args.census, args.radius, args.pairs)
    else:
        calibrate(args.pairs, args.radius)
