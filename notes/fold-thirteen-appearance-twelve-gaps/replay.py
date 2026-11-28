"""Check thirteen appearances with twelve or ten odd reflection gaps."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations_with_replacement
from math import lcm
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from saturate import records, viable
from third_filter import output_jets, saturated

ROOT = Path(__file__).resolve().parent
ORDER = 5


def shapes(ten):
    if not ten:
        return ['100000000000']
    representatives = set()
    for indices in combinations_with_replacement(range(10), 3):
        shape = tuple(indices.count(i) for i in range(10))
        canonical = max(q[i:] + q[:i] for q in (shape, shape[::-1]) for i in range(10))
        representatives.add(''.join(map(str, canonical)))
    assert len(representatives) == 14
    return sorted(representatives, reverse=True)


def capture(output, *command):
    with output.open('w') as stream:
        run(command, stdout=stream, check=True)


def line_count(path):
    with path.open() as stream:
        return sum(1 for _ in stream)


def check_shape(directory, shape, ten):
    residues, first, second, cubic_input, cubic_output = (
        directory/f'{stage}-{shape}' for stage in ('residues', 'first', 'second', 'cubic-in', 'cubic-out')
    )
    shape_argument = [shape] if ten else []
    capture(residues, directory/'screen', *shape_argument)
    capture(first, directory/'first', shape, residues)
    capture(second, directory/'second', shape, first)
    raw_count = 0
    cases = []
    with cubic_input.open('w') as destination:
        for profile, parameters, equations in records(second):
            raw_count += 1
            reason, parameters, equations = viable(shape, profile, parameters, equations, ORDER)
            if reason != 'retained':
                continue
            scale = lcm(*(q.denominator for row in parameters for q in row))
            print(*profile, scale, *(int(scale*q) for row in parameters for q in row), file=destination)
            cases.append((profile, parameters))
    outcomes = Counter()
    if cases:
        capture(cubic_output, directory/'higher', shape, '3', cubic_input)
        for (profile, parameters), jets in zip(cases, output_jets(cubic_output, ORDER), strict=True):
            equations = [p for level in jets for p in level if p]
            reason, _, _ = saturated(shape, profile, parameters, equations, 3, ORDER)
            assert reason in {
                'vanishing product 0', 'vanishing product 1', 'vanishing product 2',
                'affine contradiction',
            }, (shape, profile, reason)
            outcomes[reason] += 1
    counts = line_count(residues), line_count(first), raw_count, len(cases)
    print(shape, counts, dict(outcomes), flush=True)
    return counts, outcomes


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--ten', action='store_true', help='check the ten-gap case instead')
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    with TemporaryDirectory(prefix='burau-thirteen-gap-') as temp:
        directory = Path(temp)
        for program in ('screen', 'first', 'second', 'higher'):
            source = 'screen_shapes' if args.ten and program == 'screen' else program
            libraries = [] if program == 'screen' else ['-lgmpxx', '-lgmp']
            arcs = 10 if args.ten else 12
            run(['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Wpedantic',
                 '-DBURAU_CYCLIC_ORDER=5', f'-DBURAU_ARC_COUNT={arcs}', ROOT/f'{source}.cpp',
                 *libraries, '-o', directory/program], check=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(lambda shape: check_shape(directory, shape, args.ten), shapes(args.ten)))
    totals = tuple(map(sum, zip(*(counts for counts, _ in results))))
    statuses = Counter()
    for _, state in results:
        statuses.update(state)
    assert totals == ((232010, 2461, 56, 22) if args.ten else (10045, 515, 8, 4)), totals
    expected = {'vanishing product 0': 4}
    if args.ten:
        expected.update({'vanishing product 1': 8, 'vanishing product 2': 8, 'affine contradiction': 2})
    assert statuses == expected, statuses
    print('Totals', totals, dict(statuses))


if __name__ == '__main__':
    main()
