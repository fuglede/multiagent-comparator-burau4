"""Validate shard coverage and aggregate terminal sweep counters."""

import argparse
from ast import literal_eval
from collections import Counter
from pathlib import Path

from double_pivot import SHAPES
from heavy_jet_check import verify as verify_jet_certificates


def summarize(residues, logs, shards):
    certificates = verify_jet_certificates()
    certified_counts = Counter()
    expected = [Counter() for _ in range(shards)]
    shape_count = len(SHAPES)
    seen_inputs = set()
    for line in residues.read_text().splitlines():
        shape, *powers = map(int, line.split())
        assert 0 <= shape < shape_count and len(powers) == 5
        assert all(0 <= power < 6 for power in powers)
        key = shape, tuple(powers)
        assert key not in seen_inputs
        seen_inputs.add(key)
        if shape in certificates:
            certified_counts[shape] += 1
        else:
            expected[shape % shards][shape] += 1

    statuses = [tuple(map(int, line.split())) for line in (logs/'exit-codes.txt').read_text().splitlines()]
    assert statuses == [(shard, 0) for shard in range(shards)], statuses
    total = Counter()
    for shard, counts in enumerate(expected):
        text = (logs/f'shard-{shard}.log').read_text().splitlines()
        progress = [line.split(' ', 2)[1:] for line in text if line.startswith('shape ')]
        assert [int(shape) for shape, _ in progress] == sorted(counts), (shard, progress)
        visited = 0
        for shape, current in progress:
            assert literal_eval(current).get('finite field survivors', 0) == visited, (shard, shape)
            visited += counts[int(shape)]
        terminals = [line.split(' ', 2)[1:] for line in text if line.startswith('terminal ')]
        assert len(terminals) == 1 and int(terminals[0][0]) == shard, terminals
        terminal = literal_eval(terminals[0][1])
        assert terminal.get('finite field survivors', 0) == visited, (shard, terminal)
        total.update(terminal)
        print(shard, len(counts), terminal)
    assert total['finite field survivors'] + sum(certified_counts.values()) == len(seen_inputs)
    print('Shapes with no initial residues:', shape_count - len(certificates) - sum(map(len, expected)))
    print('Shapes excluded through support solver:', sum(map(len, expected)))
    print('Shapes excluded via jet identities:', dict(certified_counts))
    print('Verified support totals:', dict(total))
    print('Verified initial residues:', len(seen_inputs))
    print('Verified total shapes:', shape_count)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('residues', type=Path)
    parser.add_argument('logs', type=Path)
    parser.add_argument('shards', type=int)
    args = parser.parse_args()
    summarize(args.residues, args.logs, args.shards)
