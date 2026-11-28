"""Exact replay for 8 <= abs(c) <= 134 in the seven-gap three/two split."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from runpy import run_path
from subprocess import run
from sys import path
from tempfile import TemporaryDirectory

from flint import fmpz_poly

NOTES = Path(__file__).resolve().parents[1]
path.insert(0, str(NOTES / 'fold-seven-gap-three-two-finite-search'))
from scan_pairs import screen

SEPARATED = run_path(str(NOTES / 'fold-seven-gap-three-two-short-separation' / 'check.py'))
coefficients, weight, inspect_partitions = (
    SEPARATED[name] for name in ('coeffs', 'weight', 'inspect_partitions')
)
C, D, E = SEPARATED['blocks']
SOURCE = NOTES / 'fold-seven-gap-three-two-close-phase-sums' / 'prefixes.cpp'
SHORT_LINES = (*range(8, 53), *range(-8, -35, -1))


def prefix_rows():
    rows = []
    failure_sizes = {}
    for c in SHORT_LINES:
        shift = fmpz_poly([0]*abs(c)+[1])
        V = D + shift*C if c > 0 else C + shift*D
        target = coefficients(E*V)
        budget = weight(E) + weight(V)
        assert target[0] == -1 and budget == 20
        allowed, rejected = inspect_partitions(E, V, fmpz_poly())
        assert len(allowed) == 2
        size = max(rejected.values())
        assert size <= 3
        failure_sizes[c] = size
        tests = {pair: size-1 for pair, size in rejected.items()}
        tests.update(dict.fromkeys(allowed, 0))
        rows.extend(([c, 1, 4*abs(c)+145, budget, len(target), 1],
                     target, [E.degree()+V.degree(), len(tests)]))
        for (a, b), quiet in tests.items():
            rows.append([quiet, len(a), *a, len(b), *b])
    data = '\n'.join(' '.join(map(str, row)) for row in rows)+'\n'
    return data, failure_sizes


def tail_cutoffs():
    data, failure_sizes = prefix_rows()
    with TemporaryDirectory(prefix='burau-close-difference-') as work:
        binary = Path(work) / 'prefixes'
        run(['c++', '-std=c++17', '-O2', SOURCE, '-o', binary], check=True)
        checked = run([binary], input=data, encoding='ascii', capture_output=True, check=True)
    tails = {}
    largest_state_list = 0
    for row in checked.stdout.splitlines():
        c, direction, length, remaining, peak = map(int, row.split())
        assert direction == 1 and not remaining and c not in tails
        ensure_gap = 7 + failure_sizes[c]
        if c > 0:
            tails[c] = max(2*length-c-8, ensure_gap)
        else:
            tails[c] = max(2*length-8, ensure_gap-c)
        largest_state_list = max(largest_state_list, peak)
    assert set(tails) == set(SHORT_LINES) and largest_state_list == 4538
    print(f'All {len(tails)} two-block prefixes closed, peak {largest_state_list} states.', flush=True)
    for c in range(53, 135):
        tails[c] = 54
    for c in range(35, 135):
        tails[-c] = c + 36
    assert set(tails) == {c for c in range(-134, 135) if 8 <= abs(c) <= 134}
    return tails


def check_common_roots():
    d = fmpz_poly([0, 1])
    delta = 1-d*d
    x = -1-d
    previous, trace = fmpz_poly([2]), x
    core = delta**3+d**4
    multiplier = d*d*delta
    seventh = fmpz_poly([-1, -1, 2, 1])
    seventh_count = 0
    assert seventh.factor()[1] == [(seventh, 1)]
    for k in range(1, 135):
        if k > 1:
            previous, trace = trace, x*trace-previous
        if k < 8:
            continue
        polynomial = core-multiplier*trace
        assert polynomial(-3) == -287
        assert polynomial.degree() == k+4
        assert int(polynomial.leading_coefficient()) * (-1)**(k+4) == 1
        if k % 7 == 0:
            polynomial, remainder = divmod(polynomial, seventh)
            assert not remainder and polynomial % seventh
            seventh_count += 1
        content, factors = polynomial.factor()
        assert abs(content) == 1 and len(factors) == 1 and factors[0][1] == 1
    assert seventh_count == 18
    print('All 127 common-root polynomials have one irreducible nonseventh part.', flush=True)


def check_pair(pair):
    status, survivors, _ = screen(pair)
    assert not survivors, (pair, survivors)
    return status


def check_finite(tails, jobs):
    pairs = [(r, c) for c in sorted(tails) for r in range(1, tails[c])]
    assert len(pairs) == 21894 and max(r for r, _ in pairs) == 169
    totals = Counter()
    with ProcessPoolExecutor(jobs) as workers:
        for status in workers.map(check_pair, pairs, chunksize=24):
            totals.update(status)
    assert totals == {
        'pairs': 21894,
        'pure seventh': 882,
        'both nonunit': 148,
        'minus-one': 96,
        'third-root': 52,
    }, totals
    print('Finite pairs and split exclusions', dict(totals), flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    tails = tail_cutoffs()
    check_common_roots()
    check_finite(tails, args.jobs)


if __name__ == '__main__':
    main()
