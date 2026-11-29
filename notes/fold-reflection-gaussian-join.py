"""Compare the packed Gaussian join with a direct Laurent specialization."""

from argparse import ArgumentParser
from collections import Counter
from functools import reduce
from pathlib import Path
from runpy import run_path
from subprocess import check_output
import sys


notes = Path(__file__).resolve().parent
saved_argv = sys.argv
try:
    sys.argv = ["verify_sweep.py", str(Path(__file__))]
    source = run_path(str(notes / "fold-odd-reflection-sweep/verify_sweep.py"))
finally:
    sys.argv = saved_argv

units = ((1, 0), (0, 1), (-1, 0), (0, -1))
identity = tuple(tuple((int(i == j), 0) for j in range(3)) for i in range(3))


def at_i(polynomial):
    return tuple(sum(c * units[d % 4][j] for d, c in polynomial.items()) for j in range(2))


def dot(row, column):
    pairs = tuple(zip(row, column))
    return (sum(a * c - b * d for (a, b), (c, d) in pairs),
            sum(a * d + b * c for (a, b), (c, d) in pairs))


def multiply(left, right):
    return tuple(tuple(dot(row, column) for column in zip(*right)) for row in left)


generators = tuple(tuple(tuple(at_i(p) for p in row) for row in matrix)
                   for matrix in source['generators'])


def passes_fourth_root(word):
    matrix = reduce(multiply, (generators[int(c)] for c in word), identity)
    return multiply(matrix, matrix) == identity


def sweep(binary, length, prefixes, flags, indexed=False, heights=None):
    args = [str(binary), '1', str(length)]
    if indexed:
        args.extend(['--indexed-batch', '4'])
        if heights is not None:
            args.extend(['--left-height', *map(str, heights)])
        args.extend([*flags, '--moments', '--indexed'])
        text = check_output(args, input='\n'.join(prefixes) + '\n', text=True)
        result = {}
        for block in text.split('shard ')[1:]:
            prefix, records = block.split('\n', 1)
            assert prefix not in result
            result[prefix] = source['parse_output'](records)
        assert result.keys() == set(prefixes)
        return result
    return {prefix: source['parse_output'](check_output(
        [*args, '--necklaces', prefix, *flags, '--moments'], text=True)) for prefix in prefixes}


def indexed_prefixes(length):
    data = notes / 'fold-odd-reflection-sweep' / f'length{length}.tsv'
    prefixes = set()
    for row in data.read_text().splitlines()[1:]:
        fields = row.split('\t')
        if len(fields) < 3 or fields[2] in {'', '-'}:
            continue
        for word in fields[2].split(','):
            turns = tuple((int(b) - int(a)) % 3 - 1 for a, b in zip(word, word[1:] + word[:1]))
            prefixes.add(''.join(map(str, turns[:length // 2])))
    ordered = sorted(prefixes)
    return [ordered[i * (len(ordered) - 1) // 3] for i in range(4)]


def compare(baseline, gaussian, length, prefixes, flags, indexed=False):
    before = sweep(baseline, length, prefixes, flags)
    after = sweep(gaussian, length, prefixes, flags)
    expected = {prefix: {word for word in words if passes_fourth_root(word)}
                for prefix, (words, _) in before.items()}
    for prefix, (words, counts) in after.items():
        assert words == expected[prefix]
        assert counts[length] == (before[prefix][1][length][0], len(words))
    if indexed:
        assert sweep(gaussian, length, prefixes, flags, indexed=True) == after
        split = {prefix: (set(), 0) for prefix in prefixes}
        for heights in ((-length, -1), (0, 0), (1, length)):
            for prefix, (words, counts) in sweep(gaussian, length, prefixes, flags,
                                                 indexed=True, heights=heights).items():
                prior, count = split[prefix]
                assert not prior.intersection(words)
                split[prefix] = prior | words, count + counts[length][0]
        for prefix, (words, count) in split.items():
            assert after[prefix] == (words, {length: (count, len(words))})
    classes = Counter()
    for wordset in expected.values():
        for word in wordset:
            exponent = sum(letter for letter in source['half_word'](word) if abs(letter) == 1)
            height = sum(letter // 2 for letter in source['half_word'](word) if abs(letter) == 2)
            classes[exponent % 2, height % 4] += 1
    print(f'length {length}, {len(prefixes)} shards, {sum(v[1][length][0] for v in before.values())} words, '
          f'{sum(len(v[0]) for v in before.values())} before, {sum(classes.values())} at i, {dict(classes)}',
          flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('baseline', type=Path)
    parser.add_argument('gaussian', type=Path)
    parser.add_argument('--width', type=int, choices=(22, 28), default=22)
    args = parser.parse_args()
    baseline, gaussian = args.baseline.resolve(), args.gaussian.resolve()
    for flags in ([], ['--prime31']):
        if args.width == 22:
            for length in (9, 13, 17, 21):
                compare(baseline, gaussian, length, [''], flags)
            prefix = '0' * 20 + '1'
            compare(baseline, gaussian, 43, indexed_prefixes(43) + [prefix], flags, indexed=True)
        else:
            prefix, length = '000001000101110111010011110', 55
            words, totals = sweep(baseline, length, [prefix], flags)[prefix]
            expected = {word for word in words if passes_fourth_root(word)}
            indexed = sweep(gaussian, length, [prefix], flags, indexed=True, heights=(0, 0))
            assert indexed[prefix] == (expected, {length: (totals[length][0], len(expected))})
            assert (totals[length][0], len(words), len(expected)) == (14119758, 176, 84)
            print(f'length 55, {14119758:,} words, 176 before, 84 at i, {flags}', flush=True)


if __name__ == '__main__':
    main()
