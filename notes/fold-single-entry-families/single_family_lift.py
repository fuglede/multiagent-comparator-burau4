"""Couple two finite power subgroups before the exact single-entry template replay."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from struct import Struct, iter_unpack
from subprocess import PIPE, Popen

import single_family_pairs as base

LIFT_FIELD = 998_244_353
LIFT_PARAMETER = pow(3, (LIFT_FIELD - 1) // 64, LIFT_FIELD)
LIFT_POWERS = tuple(pow(LIFT_PARAMETER, 6 * i, LIFT_FIELD) for i in range(32))
H_FIXED = base.solver['SINGLE']['fixed_by_shear']


def right_representative(word):
    return not word or word[0] == 2 or word == (-2,) or word[:2] == (-2, -2)


def verified_quotient_generators():
    generator_a = (1,)
    generator_c = (-2, 1, 2)
    for word, power in ((generator_a, -1), (generator_c, 1)):
        assert H_FIXED(word)
        matrix = base.BUR(base.SUBSTITUTE(word, base.FOLD))
        assert base.first_column(matrix) == ({power: -1}, {}, {})
    assert pow(LIFT_PARAMETER, 32, LIFT_FIELD) == LIFT_FIELD - 1
    assert len(set(LIFT_POWERS)) == 32


def finite_modes(exact, parameter, modulus):
    values = {word: base.eval_matrix(matrix, parameter, modulus) for word, matrix in exact.items()}
    projections = tuple(base.eval_matrix(mode, parameter, modulus) for mode in base.MODES)
    products = {w: tuple(base.matrix_times(mode, m, modulus) for mode in projections)
                for w, m in values.items()}

    def left(family):
        u, v = family
        return tuple(base.vector_times(values[u][2], mode, modulus) for mode in products[v])

    def right(family):
        x, y = map(base.INVERSE, family)
        return tuple(base.first_column(base.matrix_times(values[y], mode, modulus))
                     for mode in products[x])

    return left, right


def prepare(radius):
    tiles, exact, row_keys, column_keys, left1, right1 = base.prepare(radius)
    left2, right2 = finite_modes(exact, LIFT_PARAMETER, LIFT_FIELD)
    buckets = []
    for b, group in row_keys.items():
        rows = [(family, left1[family], left2(family))
                for families in group.values() for family in families]
        columns = [(family, right1[family], right2(family))
                   for families in column_keys[b].values() for family in families
                   if right_representative(family[0])]
        if columns:
            buckets.append((b, rows, columns))
    return tiles, exact, buckets


def canonical_split(left, right, radius):
    if left and right and left[-1] == right[-1]:
        return False
    return (not left or len(right) == radius or
            base.CANONICAL(right + (-left[-1],)) != right + (-left[-1],))


def native_pass(rows, columns, binary, radius=None):
    header, pair_format = Struct('@N'), Struct('@II')
    canonical = radius is not None
    payload = [f'{len(rows)} {len(columns)}' + (f' {radius}' if canonical else '')]
    for groups in (rows, columns):
        for (_, suffix), first, second in groups:
            record = [str(number) for vector in first + second for number in vector]
            if canonical:
                blocked = 1 if suffix == (-2,) else -1 if suffix == (1, -2) else 0
                record[:0] = map(str, (len(suffix), suffix[-1] if suffix else 0, blocked))
            payload.append(' '.join(record))
    command = [binary, '--canonical-splits'] if canonical else [binary]
    with Popen(command, stdin=PIPE, stdout=PIPE) as proc:
        result, _ = proc.communicate(('\n'.join(payload) + '\n').encode('ascii'))
        if proc.returncode or len(result) < header.size:
            raise RuntimeError('Native residue sieve failed.')
    count, = header.unpack_from(result)
    payload = result[header.size:]
    if len(payload) != count * pair_format.size:
        raise RuntimeError('Native residue sieve returned an invalid pair list.')
    return iter_unpack(pair_format.format, payload)


def python_pass(row, column, phase_index, inverse):
    _, left1, left2 = row
    _, right1, right2 = column
    p, q = base.SUBGROUP_FIELD, LIFT_FIELD
    a, b, c, d = (base.dot_mod(x, y, p) for x, y in product(left1, right1))
    aa, bb, cc, dd = (base.dot_mod(x, y, q) for x, y in product(left2, right2))
    for m, alpha in enumerate(base.POWERS):
        origin = (a + c*alpha) % p
        direction = (b + d*alpha) % p
        if direction:
            n = phase_index.get(-origin * inverse[direction] % p)
            if n is None:
                continue
            bs = (LIFT_POWERS[n], LIFT_POWERS[n+16])
        elif origin:
            continue
        else:
            bs = LIFT_POWERS
        for x, y in product((LIFT_POWERS[m], LIFT_POWERS[m+16]), bs):
            if not (aa + bb*y + cc*x + dd*x*y) % q:
                return True
    return False


def check_sieve(binary, inverse):
    checked = 0
    phases = {alpha: m for m, alpha in enumerate(base.POWERS)}
    for _, rows, columns in prepare(2)[2]:
        expected = [(i, j) for i, row in enumerate(rows) for j, column in enumerate(columns)
                    if python_pass(row, column, phases, inverse)]
        assert expected == list(native_pass(rows, columns, binary))
        canonical = [(i,j) for i,j in expected if canonical_split(rows[i][0][1],columns[j][0][1],2)]
        assert canonical == list(native_pass(rows, columns, binary, 2))
        checked += len(rows)*len(columns)
    print(f'Compared the entire native residue sieve against Python on {checked:,} ordered pairs.')


def search(radius, binary, sieve_only):
    tiles, exact, buckets = prepare(radius)
    counts = Counter()
    seen = set()
    left_fixed = {u: H_FIXED(base.REDUCE(u + base.L + base.INVERSE(u))) for u in tiles}
    for b, rows, columns in sorted(buckets, key=lambda bucket: abs(bucket[0])):
        counts['signed-b pairs'] += len(rows)*len(columns)
        left_cache, right_cache = {}, {}
        for i, j in native_pass(rows, columns, binary):
            counts['coupled residue pairs'] += 1
            left, right = rows[i][0], columns[j][0]
            u, middle, z = base.relative_tiles(left, right)
            relative = u, middle, z
            if relative in seen:
                continue
            seen.add(relative)
            counts['unique templates'] += 1
            if left_fixed[u] and left_fixed[right[0]] and H_FIXED(base.REDUCE(u + middle + z)):
                counts['all words shear-fixed'] += 1
                continue
            if sieve_only:
                continue
            counts['exact search templates'] += 1
            if left not in left_cache:
                left_cache[left] = base.modes_exact(left, exact, False)
            if right not in right_cache:
                right_cache[right] = base.modes_exact(right, exact, True)
            terms = base.terms_exact(left_cache[left], right_cache[right])
            solution = base.solver['solve'](terms, 2)
            if not solution:
                counts['exact empty'] += 1
                continue
            counts['exact nonempty'] += 1
            for _, (origin, basis) in solution:
                counts[f'solution rank {len(basis)}'] += 1
                for exponents in base.solver['points_on_family'](origin, basis, base.SLOPES):
                    counts['free candidate checks'] += 1
                    assert not base.solver['evaluation'](terms, exponents)
                    word = base.solver['expanded_word'](relative, exponents)
                    candidate = base.CANDIDATE(word)
                    assert (not candidate) == H_FIXED(word)
                    if candidate:
                        assert base.solver['witness'](relative, exponents, True)
                        counts['witnesses'] += 1
        print(f'Finished signed b={b} with {counts["unique templates"]:,} distinct templates so far.', flush=True)
    if not sieve_only:
        counts.setdefault('witnesses', 0)
    print(f'Radius {radius}: {len(tiles):,} left tiles and {sum(map(right_representative, tiles)):,} right endpoint tiles.')
    print(dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tile-radius', type=int, default=3)
    parser.add_argument('--binary', default='./lift-incidence')
    parser.add_argument('--sieve-only', action='store_true')
    opts = parser.parse_args()
    if opts.tile_radius < 0:
        parser.error('tile radius must be nonnegative')
    binary = str(Path(opts.binary).resolve())
    base.peripheral['exact_checks']()
    base.solver['SINGLE']['algebra_checks']()
    base.subgroup_prerequisites()
    verified_quotient_generators()
    inverse = base.inverse_table(base.SUBGROUP_FIELD)
    base.calibrate(inverse)
    check_sieve(binary, inverse)
    search(opts.tile_radius, binary, opts.sieve_only)


if __name__ == '__main__':
    main()
