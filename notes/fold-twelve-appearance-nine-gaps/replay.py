"""Check every twelve-appearance nine-gap arc shape and its residual jets."""

from argparse import ArgumentParser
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
EXPECTED = {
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


def shape_labels():
    representatives = set()
    for locations in combinations_with_replacement(range(9), 3):
        shape = tuple(locations.count(i) for i in range(9))
        canonical = max(s[i:] + s[:i] for s in (shape, shape[::-1]) for i in range(9))
        representatives.add(''.join(map(str, canonical)))
    assert representatives == set(EXPECTED)
    return sorted(representatives, reverse=True)


def write_rows(path, rows):
    path.write_text(''.join(' '.join(map(str, row)) + '\n' for row in rows))


def capture(output, *command):
    with output.open('w') as stream:
        run(command, stdout=stream, check=True)


def check_shape(scratch, shape):
    residues, first, second = (scratch / f'{stage}-{shape}' for stage in ('residues', 'linear', 'quadratic'))
    capture(residues, scratch / 'screen', shape)
    capture(first, scratch / 'first', shape, residues)
    capture(second, scratch / 'second', shape, first) if first.stat().st_size else second.touch()
    residuals = []
    for residue, parameters, equations in records(second):
        reason, parameters, equations = viable(shape, residue, parameters, equations)
        assert reason == 'retained'
        residuals.append((residue, parameters, equations))
    found = (
        len(residues.read_text().splitlines()),
        len(first.read_text().splitlines()),
        len(residuals),
    )
    assert found == EXPECTED[shape], (shape, found)
    print(shape, f'{found[0]} field, {found[1]} first-jet, {found[2]} second-jet survivors', flush=True)
    return shape, residuals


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


def recheck_cubic(scratch, cases):
    def encoded_profiles():
        for residues, parameters, _ in cases:
            scale = lcm(*(q.denominator for row in parameters for q in row))
            yield [*residues, scale, *(int(scale*q) for row in parameters for q in row)]

    inputs, outputs = scratch / 'cubic-inputs', scratch / 'cubic-outputs'
    write_rows(inputs, encoded_profiles())
    capture(outputs, scratch / 'higher', '100100100', '3', inputs)
    for (residues, parameters, _), jets in zip(cases, output_jets(outputs), strict=True):
        equations = [poly for level in jets for poly in level if poly]
        reason, _, _ = saturated('100100100', residues, parameters, equations, 3)
        assert reason == 'vanishing product', (residues, reason)
    print(f'100100100: all {len(cases)} third-jet checks force the product of the interiors to vanish')


def compile_programs(scratch, compiler):
    for name in ('screen', 'first', 'second', 'higher', 'first11', 'second11'):
        source = name.removesuffix('11')
        flags = ['-DBURAU_CYCLIC_ORDER=11'] if name.endswith('11') else []
        libraries = [] if name == 'screen' else ['-lgmpxx', '-lgmp']
        run([compiler, '-std=c++20', '-O3', '-Wall', '-Wextra', '-Wpedantic', *flags,
             SOURCE / f'{source}.cpp', *libraries, '-o', scratch / name], check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    with TemporaryDirectory(prefix='burau-twelve-nine-gap-') as directory:
        scratch = Path(directory)
        compile_programs(scratch, args.cxx)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tails = dict(pool.map(lambda shape: check_shape(scratch, shape), shape_labels()))
        recheck_affine(scratch, tails['101010000'])
        recheck_cubic(scratch, tails['100100100'])
    assert tuple(map(sum, zip(*EXPECTED.values()))) == (611586, 465, 16)


if __name__ == '__main__':
    main()
