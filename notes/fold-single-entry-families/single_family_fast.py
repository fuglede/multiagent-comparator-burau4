"""Use finite residues and exact first jets before Laurent single-entry search."""

import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from time import monotonic

import first_jet_profiles as jet
import single_family_lift as lifted
import single_family_pairs as base

S = base.solver


def precompute(matrices):
    return tuple((point, d, derivative_d, {w: jet.values(m, point) for w, m in matrices.items()},
                  {w: jet.values(m, point, True) for w, m in matrices.items()}, jet.values(base.Q, point))
                 for point, d, derivative_d in ((-1, 1, -1), (1, 3, 3)))


def verify_profiles(inverse):
    _, matrices, buckets = lifted.prepare(1)
    profiles = precompute(matrices)
    phases = {value: exponent for exponent, value in enumerate(base.POWERS)}
    comparisons = 0
    for _, rows, columns in buckets:
        for row, column in product(rows, columns):
            f, g = row[0], column[0]
            terms = base.terms_exact(base.modes_exact(f, matrices, False), base.modes_exact(g, matrices, True))
            constraints = S['specialized_constraints'](terms, 2)
            lattice = jet.first_jet(jet.jets(profiles, f, False), jet.jets(profiles, g, True))
            if lattice:
                origin, basis = lattice
                key = S['rref']([b + (0,) for b in basis] + [origin + (1,)])
            for m, n in product(range(-2, 3), repeat=2):
                expected = constraints is not None and all(a*m+b*n == c for (a,b),c in constraints)
                assert expected == bool(lattice and S['lies_in_span']((m,n,1), key))
                if not S['evaluation'](terms, (m,n)):
                    assert lifted.python_pass(row, column, phases, inverse)
                comparisons += 1
    print(f'Checked jets and compatible residues at {comparisons:,} exact small parameter points.')


def all_jet_points_fixed(relative, lattice):
    origin, basis = lattice
    points = S['points_on_family'](origin, basis, base.SLOPES)
    return all(abs(m)+abs(n) <= 128 and lifted.H_FIXED(S['expanded_word'](relative, (m,n)))
               for m,n in points)


def zero_loci(terms, lattice):
    """Find all remaining zeros by branching on ties of minimum degree."""
    def visit(terms, origin, basis):
        if not terms:
            yield origin, basis
            return
        minima = {}
        for slope, degree in terms:
            minima[slope] = min(degree, minima.get(slope, degree))
        for (left, a), (right, b) in combinations(minima.items(), 2):
            equation = tuple(x-y for x,y in zip(left,right))
            cut = S['integer_hyperplane'](equation, b-a)
            if cut is None:
                continue
            start, directions = cut
            reduced = S['restrict'](terms, start, directions)
            new_origin = S['add'](origin, S['combine'](start,basis,2))
            new_basis = tuple(S['combine'](v,basis,2) for v in directions)
            yield from visit(reduced, new_origin, new_basis)

    origin, basis = lattice
    found = {}
    for point, directions in visit(S['restrict'](terms, origin, basis), origin, basis):
        key = S['rref']([v+(0,) for v in directions] + [point+(1,)])
        found.setdefault(key, (point, directions))
    maximal = []
    for key, value in sorted(found.items(), key=lambda item: -len(item[0])):
        if any(all(S['lies_in_span'](row, other) for row in key) for other, _ in maximal):
            continue
        maximal.append((key,value))
    return maximal


def exact_check(relative, left, right, matrices, ex_left, ex_right, lattice, compare, counts):
    if left not in ex_left:
        ex_left[left] = base.modes_exact(left, matrices, False)
    if right not in ex_right:
        ex_right[right] = base.modes_exact(right, matrices, True)
    terms = base.terms_exact(ex_left[left], ex_right[right])
    solution = zero_loci(terms, lattice)
    if compare:
        assert {key for key, _ in solution} == {key for key, _ in S['solve'](terms, 2)}
        counts['independent exact comparisons'] += 1
    if not solution:
        counts['exact empty'] += 1
        return
    counts['exact nonempty'] += 1
    for _, (origin, basis) in solution:
        counts[f'solution rank {len(basis)}'] += 1
        for exponents in S['points_on_family'](origin, basis, base.SLOPES):
            counts['free candidate checks'] += 1
            assert not S['evaluation'](terms, exponents)
            word = S['expanded_word'](relative, exponents)
            candidate = base.CANDIDATE(word)
            assert (not candidate) == lifted.H_FIXED(word)
            if candidate:
                assert S['witness'](relative, exponents, True)
                counts['witnesses'] += 1


def search(radius, binary, compare, canonical, partition):
    start = monotonic()
    tiles, matrices, buckets = lifted.prepare(radius)
    profiles = precompute(matrices)
    counts, seen = Counter(), set()
    shard, shard_count = partition
    for b, rows, columns in sorted(buckets, key=lambda bucket: abs(bucket[0])):
        rows = rows[shard::shard_count]
        counts['signed-b pairs'] += len(rows)*len(columns)
        left_jets = {item[0]: jet.jets(profiles, item[0], False) for item in rows}
        right_jets = {item[0]: jet.jets(profiles, item[0], True) for item in columns}
        exact_left, exact_right = {}, {}
        for i, j in lifted.native_pass(rows, columns, binary, radius if canonical else None):
            counts['canonical residue pairs' if canonical else 'coupled residue pairs'] += 1
            left, right = rows[i][0], columns[j][0]
            relative = base.relative_tiles(left, right)
            if not canonical:
                if relative in seen:
                    continue
                seen.add(relative)
            counts['unique templates'] += 1
            lattice = jet.first_jet(left_jets[left], right_jets[right])
            if lattice is None:
                counts['no integer jets'] += 1
                continue
            if all_jet_points_fixed(relative, lattice):
                counts['jet locus shear-fixed'] += 1
                continue
            counts['exact search templates'] += 1
            exact_check(relative, left, right, matrices, exact_left, exact_right, lattice, compare, counts)
        print(f'Finished signed b={b} with {counts["unique templates"]:,} distinct templates in {monotonic()-start:.1f}s.', flush=True)
    counts.setdefault('witnesses', 0)
    print(f'Radius {radius}: {len(tiles):,} left tiles and {sum(map(lifted.right_representative, tiles)):,} right endpoint tiles.')
    print(dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tile-radius', type=int, default=4)
    parser.add_argument('--binary', default='./lift-incidence')
    parser.add_argument('--compare-exact-solvers', action='store_true')
    parser.add_argument('--canonical-splits', action='store_true')
    parser.add_argument('--partition', nargs=2, type=int, default=(0,1), metavar=('INDEX','TOTAL'))
    options = parser.parse_args()
    if options.tile_radius < 0:
        parser.error('tile radius must be nonnegative')
    shard, total = options.partition
    if not 0 <= shard < total or (total > 1 and not options.canonical_splits):
        parser.error('Partitions require canonical splits and an index from zero to total minus one.')
    binary = str(Path(options.binary).resolve())
    base.peripheral['exact_checks']()
    S['SINGLE']['algebra_checks']()
    base.subgroup_prerequisites()
    lifted.verified_quotient_generators()
    inverse = base.inverse_table(base.SUBGROUP_FIELD)
    base.calibrate(inverse)
    lifted.check_sieve(binary, inverse)
    verify_profiles(inverse)
    search(options.tile_radius, binary, options.compare_exact_solvers, options.canonical_splits, options.partition)


if __name__ == '__main__':
    main()
