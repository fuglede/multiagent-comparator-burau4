"""Check twelve appearances with nine or seven odd gaps."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations_with_replacement
from math import lcm
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from refine import build_turns, field_profiles, prior_rows
from saturate import records, viable
from third_filter import output_jets, saturated

SOURCE = Path(__file__).resolve().parent
NINE_GAPS = {
    "300000000": (33901, 0, 0),
    "210000000": (34657, 0, 0),
    "201000000": (33649, 0, 0),
    "200100000": (33397, 2, 0),
    "200010000": (33433, 0, 0),
    "111000000": (48727, 349, 0),
    "110100000": (47215, 0, 0),
    "110010000": (47251, 0, 0),
    "110001000": (61621, 0, 0),
    "101010000": (60061, 95, 3),
    "101001000": (74431, 0, 0),
    "100100100": (103243, 19, 13),
}


SEVEN_GAPS = {
    "5000000": (24585, 278, 0),
    "4100000": (29769, 112, 0),
    "4010000": (22443, 148, 0),
    "4001000": (24857, 180, 0),
    "3200000": (23459, 245, 0),
    "3110000": (31705, 57, 0),
    "3101000": (24563, 0, 0),
    "3100100": (33731, 36, 0),
    "3100010": (25211, 14, 0),
    "3100001": (26995, 197, 0),
    "3020000": (20837, 295, 0),
    "3011000": (26215, 105, 1),
    "3010100": (28797, 121, 1),
    "3010010": (30485, 409, 3),
    "3002000": (22041, 231, 0),
    "3001100": (33297, 255, 0),
    "2210000": (22325, 56, 0),
    "2201000": (20339, 76, 0),
    "2200100": (23849, 80, 0),
    "2120000": (28657, 84, 0),
    "2111000": (26355, 187, 2),
    "2110100": (24949, 12, 0),
    "2110010": (33163, 2, 0),
    "2110001": (24299, 4, 0),
    "2102000": (22005, 66, 0),
    "2101100": (23789, 4, 0),
    "2101010": (29903, 299, 7),
    "2101001": (30469, 367, 11),
    "2100200": (23787, 112, 0),
    "2100110": (27243, 6, 0),
    "2100020": (23603, 72, 0),
    "2020100": (20341, 74, 0),
    "2011100": (25523, 65, 1),
    "2011010": (24401, 12, 0),
    "2010200": (21101, 94, 0),
    "1111100": (30085, 239, 7),
    "1111010": (45635, 0, 0),
    "1110110": (32681, 293, 4),
}


def shape_labels(arcs, expected):
    representatives = set()
    for locations in combinations_with_replacement(range(arcs), 12-arcs):
        shape = tuple(locations.count(i) for i in range(arcs))
        canonical = max(s[i:] + s[:i] for s in (shape, shape[::-1]) for i in range(arcs))
        representatives.add(''.join(map(str, canonical)))
    assert representatives == set(expected)
    return sorted(representatives, reverse=True)


def write_rows(path, rows):
    path.write_text(''.join(' '.join(map(str, row)) + '\n' for row in rows))


def capture(output, *command):
    with output.open('w') as stream:
        run(command, stdout=stream, check=True)


def check_shape(scratch, shape, order, expected):
    residues, first, second = (scratch / f'{stage}-{shape}' for stage in ('residues', 'linear', 'quadratic'))
    capture(residues, scratch / 'screen', shape)
    capture(first, scratch / 'first', shape, residues)
    capture(second, scratch / 'second', shape, first) if first.stat().st_size else second.touch()
    residuals = []
    second_count = 0
    for residue, parameters, equations in records(second):
        second_count += 1
        reason, parameters, equations = viable(shape, residue, parameters, equations, order)
        if reason == 'retained':
            residuals.append((residue, parameters, equations))
    found = (
        len(residues.read_text().splitlines()),
        len(first.read_text().splitlines()),
        len(residuals),
    )
    assert found == expected[shape], (shape, found)
    print(shape, f'{found[0]} field, {found[1]} first-jet, {found[2]} second-jet survivors', flush=True)
    return shape, (residuals, second_count)


def recheck_affine(scratch, cases):
    matrices = build_turns()
    collected = []
    residue_count = 0
    for i, (_, parameters, equations) in enumerate(cases):
        assert not any(any(row) for row in equations)
        profiles = field_profiles(parameters, matrices)
        assert len(profiles) == (2541 if i == 0 else 1)
        residue_count += len(profiles)
        candidates, priors, first = (
            scratch / f'{stage}-{i}' for stage in ('order11', 'priors', 'linear11')
        )
        write_rows(candidates, profiles)
        write_rows(priors, prior_rows(parameters))
        capture(first, scratch / 'first11', '101010000', candidates, priors)
        collected.extend(first.read_text().splitlines())
    assert residue_count == 2543 and len(collected) == 121
    first = scratch / 'linear11-all'
    first.write_text('\n'.join(collected) + '\n')
    second = scratch / 'quadratic11'
    capture(second, scratch / 'second11', '101010000', first)
    assert not second.stat().st_size
    print('101010000: all 121 remaining order-eleven profiles excluded by second derivatives')


def recheck_cubic(scratch, shape, cases, order):
    def encoded_profiles():
        for residues, parameters, _ in cases:
            scale = lcm(*(q.denominator for row in parameters for q in row))
            yield [*residues, scale, *(int(scale*q) for row in parameters for q in row)]

    inputs, outputs = scratch / 'cubic-inputs', scratch / 'cubic-outputs'
    write_rows(inputs, encoded_profiles())
    capture(outputs, scratch / 'higher', shape, '3', inputs)
    counts=Counter()
    for (residues, parameters, _), jets in zip(cases, output_jets(outputs, order), strict=True):
        equations = [poly for level in jets for poly in level if poly]
        reason, _, _ = saturated(shape, residues, parameters, equations, 3, order)
        assert reason.startswith('vanishing product'), (shape, residues, reason)
        counts[reason]+=1
    print(f'{shape}: {len(cases)} third-jet exclusions {dict(counts)}')
    return counts


def compile_programs(scratch, compiler, order):
    programs = ["screen", "first", "second", "higher"]
    if order == 7:
        programs += ["first11", "second11"]
    for name in programs:
        source = name.removesuffix('11')
        flags = [f'-DBURAU_CYCLIC_ORDER={11 if name.endswith("11") else order}']
        libraries = [] if name == 'screen' else ['-lgmpxx', '-lgmp']
        run([compiler, '-std=c++20', '-O3', '-Wall', '-Wextra', '-Wpedantic', *flags,
             SOURCE / f'{source}.cpp', *libraries, '-o', scratch / name], check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--seven', action='store_true', help='check the seven-gap case instead')
    args = parser.parse_args()
    order, arcs, expected = (5, 7, SEVEN_GAPS) if args.seven else (7, 9, NINE_GAPS)
    with TemporaryDirectory(prefix='burau-twelve-gap-') as directory:
        scratch = Path(directory)
        compile_programs(scratch, args.cxx, order)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tails = dict(pool.map(lambda shape: check_shape(scratch, shape, order, expected),
                                  shape_labels(arcs, expected)))
        if args.seven:
            assert sum(second_count for _,second_count in tails.values()) == 83
            cubic_counts = Counter()
            for shape, (cases, _) in tails.items():
                if cases:
                    cubic_counts.update(recheck_cubic(scratch, shape, cases, order))
            assert cubic_counts == {"vanishing product 0": 4, "vanishing product 1": 8,
                                    "vanishing product 2": 16, "vanishing product 3": 9}
        else:
            recheck_affine(scratch, tails['101010000'][0])
            assert recheck_cubic(scratch, '100100100', tails['100100100'][0], order) == {
                "vanishing product 3": 13
            }
    totals = tuple(map(sum, zip(*expected.values())))
    assert totals == ((1013492, 4887, 37) if args.seven else (611586, 465, 16))


if __name__ == '__main__':
    main()
