"""Adjust shard counts affected by the old unsigned repeated-suffix buffer."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

WORD_MASK = (1 << 32) - 1


def count_after_raise(head, suffix_width):
    """Count tails by weight after the period has just risen past half."""
    counts = [[0] * (length + 1) for length in range(suffix_width)]
    counts[0][0] = 1
    for length in range(1, suffix_width):
        ones = 0
        for i in range(length):
            if head[i]:
                ones += 1
            else:
                for rest, count in enumerate(counts[length - i - 1]):
                    counts[length][ones + 1 + rest] += count
    return counts


def completion_count(baseline, width, bound, residue, period_divides, counts):
    """Count the no-increase tail and each possible first increase."""
    total = used = 0
    for remaining in range(width - 1, -1, -1):
        if (baseline >> remaining) & 1:
            used += 1
        elif used < bound:
            wanted = (residue - used - 1) % 3
            end = min(remaining, bound - used - 1)
            total += sum(counts[remaining][j] for j in range(wanted, end + 1, 3))
    return total + int(period_divides and used <= bound and used % 3 == residue)


def correction(length, shard_width, suffix_width):
    cutoff = length - suffix_width
    changes = Counter()
    for final_period in range(1, min(cutoff, suffix_width - 1) + 1):
        repetitions = (suffix_width + final_period - 1) // final_period
        repeated_width = final_period * repetitions
        if repeated_width <= 32:
            continue

        turns = [0] * (cutoff + 1)

        def visit(position, period, ones):
            if position <= final_period:
                inherited = turns[position - period]
                for bit in range(inherited, 2):
                    if ones + bit <= length // 2:
                        turns[position] = bit
                        visit(position + 1, period if bit == inherited else position, ones + bit)
                return
            if period != final_period:
                return

            # Larger increases are impossible on a branch with this final period.
            for i in range(position, cutoff + 1):
                turns[i] = turns[i - period]
                ones += turns[i]
            if ones > length // 2:
                return
            cycle = 0
            for bit in turns[-period:]:
                cycle = 2 * cycle + bit
            repeated = 0
            for _ in range(repetitions):
                repeated = (repeated << period) | cycle
            offset = repeated_width - suffix_width
            expected = repeated >> offset
            observed = (repeated & WORD_MASK) >> offset
            if expected == observed:
                return

            counts = count_after_raise(turns[1:], suffix_width)
            args = (suffix_width, min(suffix_width, length // 2 - ones),
                    (-length - ones) % 3, length % period == 0, counts)
            delta = completion_count(expected, *args) - completion_count(observed, *args)
            if delta:
                changes["".join(str(x) for x in turns[1:shard_width + 1])] += delta

        visit(1, 1, 0)
    return {prefix: count for prefix, count in changes.items() if count}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("prefix_width", type=int)
    parser.add_argument("suffix_width", type=int)
    parser.add_argument("directory", type=Path)
    parser.add_argument("corrected", type=Path)
    args = parser.parse_args()
    if (args.length % 2 != 1 or not 16 <= args.suffix_width <= 20
            or not args.suffix_width - 2 <= args.length - args.suffix_width
            or not 1 <= args.prefix_width <= args.length - args.suffix_width):
        parser.error("require an indexed odd sweep and its two widths")
    args.corrected.mkdir(exist_ok=True)
    if any(args.corrected.iterdir()):
        parser.error("require an empty directory for the corrected shards")
    deltas = correction(args.length, args.prefix_width, args.suffix_width)
    applied = total = 0
    for path in args.directory.glob("necklace-*.txt"):
        prefix = path.stem.removeprefix("necklace-")
        assert len(prefix) == args.prefix_width
        *candidates, summary = path.read_text().splitlines()
        fields = summary.split()
        assert fields[:4] == ["necklace", "length", str(args.length), "tested"]
        assert fields[5] == "survived" and int(fields[6]) == len(candidates)
        delta = deltas.get(prefix, 0)
        count = int(fields[4]) + delta
        assert count >= len(candidates)
        fields[4] = str(count)
        (args.corrected / path.name).write_text("\n".join([*candidates, " ".join(fields)]) + "\n")
        applied += delta
        total += count
    print(f"{len(deltas)} affected prefixes in the partition, correction {sum(deltas.values()):,}.")
    print(f"Applied {applied:,} to completed shards. Corrected coverage {total:,}.")


if __name__ == "__main__":
    main()
