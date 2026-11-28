"""Search the exact single-entry criterion over two unrestricted peripheral powers."""

import argparse
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from runpy import run_path

solver = run_path(str(Path(__file__).with_name('affine_peripheral_search.py')))
peripheral = solver['previous']
BUR, MUL, DOT, SUBSTITUTE, FOLD, REDUCE, INVERSE, POWER, L = (
    solver[name] for name in ('BUR', 'MUL', 'DOT', 'SUBSTITUTE', 'FOLD', 'REDUCE', 'INVERSE',
                              'POWER', 'PERIPHERAL')
)
P, Q, D = (solver[name] for name in ('P', 'Q', 'D'))
ROW = solver['ROW']
CANDIDATE = solver['SINGLE']['candidate_word']
CANONICAL = peripheral['canonical']
MODES = (P, Q)
SLOPES = tuple(product((-1, 1), repeat=2))
SIXTH_FIELD = 65_521
SIXTH_ROOT = 16_674
SUBGROUP_FIELD = 65_537
SUBGROUP_PARAMETER = 2
POWERS = tuple(pow(SUBGROUP_PARAMETER, 6 * k, SUBGROUP_FIELD) for k in range(16))
POWER_SET = set(POWERS)


def b_exp(word):
    return sum(letter // 2 for letter in word if abs(letter) == 2)


def eval_matrix(matrix, parameter, modulus):
    return tuple(tuple(sum(c * pow(parameter, k, modulus) for k, c in entry.items()) % modulus
                       for entry in row) for row in matrix)


def dot_mod(left, right, modulus):
    return sum(a * b for a, b in zip(left, right)) % modulus


def vector_times(vector, matrix, modulus):
    return tuple(dot_mod(vector, column, modulus) for column in zip(*matrix))


def matrix_times(left, right, modulus):
    return tuple(vector_times(vector, right, modulus) for vector in left)


def first_column(matrix):
    return tuple(row[0] for row in matrix)


def normalize(vector):
    leading = next(v for v in vector if v)
    inverse = pow(leading, -1, SIXTH_FIELD)
    return tuple(v * inverse % SIXTH_FIELD for v in vector)


def inverse_table(modulus):
    inverse = [0, 1] + [0] * (modulus - 2)
    for value in range(2, modulus):
        inverse[value] = -(modulus // value) * inverse[modulus % value] % modulus
    return inverse


def prepare(radius):
    tiles = [w for w in peripheral['words'](radius) if CANONICAL(w) == w]
    exact = {w: BUR(SUBSTITUTE(w, FOLD)) for w in set(tiles) | {INVERSE(w) for w in tiles}}
    sixth = {w: eval_matrix(matrix, SIXTH_ROOT, SIXTH_FIELD) for w, matrix in exact.items()}
    second = {w: eval_matrix(matrix, SUBGROUP_PARAMETER, SUBGROUP_FIELD) for w, matrix in exact.items()}
    right_modes = {
        w: tuple(matrix_times(eval_matrix(mode, SUBGROUP_PARAMETER, SUBGROUP_FIELD), matrix, SUBGROUP_FIELD)
                 for mode in MODES)
        for w, matrix in second.items()
    }
    rows, columns = defaultdict(lambda: defaultdict(list)), defaultdict(lambda: defaultdict(list))
    finite_left, finite_right = {}, {}
    exponents = {w: b_exp(w) for w in tiles}
    for u, v in product(tiles, repeat=2):
        iu, iv = INVERSE(u), INVERSE(v)
        b = exponents[u] + exponents[v]
        row = vector_times(sixth[u][2], sixth[v], SIXTH_FIELD)
        column = tuple(dot_mod(line, first_column(sixth[iu]), SIXTH_FIELD) for line in sixth[iv])
        rows[b][normalize(row)].append((u, v))
        columns[b][normalize(column)].append((u, v))
        finite_left[u, v] = tuple(vector_times(second[u][2], mode, SUBGROUP_FIELD)
                                  for mode in right_modes[v])
        finite_right[u, v] = tuple(tuple(dot_mod(line, first_column(mode), SUBGROUP_FIELD)
                                        for line in second[iv]) for mode in right_modes[iu])
    return tiles, exact, rows, columns, finite_left, finite_right


def modes_exact(family, exact, column):
    u, v = family
    if column:
        return tuple(first_column(MUL(exact[INVERSE(v)], MUL(mode, exact[INVERSE(u)])))
                     for mode in MODES)
    return tuple(MUL((exact[u][2],), MUL(mode, exact[v]))[0] for mode in MODES)


def subgroup_pass(left, right, inverse):
    c00, c01, c10, c11 = (dot_mod(row, col, SUBGROUP_FIELD) for row, col in product(left, right))
    for alpha in POWERS:
        origin = (c00 + c10 * alpha) % SUBGROUP_FIELD
        direction = (c01 + c11 * alpha) % SUBGROUP_FIELD
        if direction == 0:
            if origin == 0:
                return True
        elif -origin * inverse[direction] % SUBGROUP_FIELD in POWER_SET:
            return True
    return False


def terms_exact(left, right):
    return {((6*i, 6*j), exponent): (coefficient,)
            for i, j in product(range(2), repeat=2)
            for exponent, coefficient in DOT(left[i], right[j]).items()}


def relative_tiles(left, right):
    u, v = left
    x, y = right
    return u, REDUCE(v + INVERSE(y)), INVERSE(x)


def subgroup_prerequisites():
    assert (SIXTH_ROOT**2 - SIXTH_ROOT + 1) % SIXTH_FIELD == 0
    assert pow(SIXTH_ROOT, 3, SIXTH_FIELD) == SIXTH_FIELD - 1
    assert pow(SUBGROUP_PARAMETER, 16, SUBGROUP_FIELD) == SUBGROUP_FIELD - 1
    assert len(POWER_SET) == 16 and pow(SUBGROUP_PARAMETER, 96, SUBGROUP_FIELD) == 1


def calibrate(inverse):
    tiles, exact, rows, columns, finite_left, finite_right = prepare(1)
    row_keys = {family: (b, point) for b, bucket in rows.items()
                for point, families in bucket.items() for family in families}
    column_keys = {family: (b, point) for b, bucket in columns.items()
                   for point, families in bucket.items() for family in families}
    row_modes = {f: modes_exact(f, exact, False) for f in finite_left}
    column_modes = {f: modes_exact(f, exact, True) for f in finite_right}
    squared_d = DOT((D,), (D,))
    raw_entries = {}
    checks = 0
    for left, right in product(finite_left, repeat=2):
        terms = terms_exact(row_modes[left], column_modes[right])
        solution = solver['solve'](terms, 2)
        for m, n in product((-1, 0, 1), repeat=2):
            w = solver['expanded_word'](relative_tiles(left, right), (m, n))
            if w not in raw_entries:
                raw_entries[w] = DOT((ROW(w)[0],), (squared_d,))
            raw = raw_entries[w]
            expected = {k + 4*(m+n): c for k, c in raw.items()}
            got = {k: c for (_, k), (c,) in solver['evaluation'](terms, (m,n)).items()}
            assert expected == got
            assert (not got) == any(solver['lies_in_span']((m,n,1), key) for key, _ in solution)
            if not got:
                b_left, point_left = row_keys[left]
                b_right, point_right = column_keys[right]
                assert b_left == b_right and not dot_mod(point_left, point_right, SIXTH_FIELD)
                assert subgroup_pass(finite_left[left], finite_right[right], inverse)
            checks += 1
    print(f'Calibrated {checks:,} ordered parameter comparisons using {len(raw_entries):,} direct Laurent words.')


def search(radius, inverse):
    tiles, exact, rows, columns, finite_left, finite_right = prepare(radius)
    counts = Counter()
    checked = set()
    for b, row_buckets in rows.items():
        column_buckets = columns[b]
        counts['signed-b pairs'] += sum(map(len, row_buckets.values())) * sum(map(len, column_buckets.values()))
        cached_left, cached_right = {}, {}
        for (row, row_families), (column, column_families) in product(row_buckets.items(), column_buckets.items()):
            counts['distinct sixth-root point pairs'] += 1
            if dot_mod(row, column, SIXTH_FIELD):
                continue
            counts['sixth-root incidence pairs'] += len(row_families) * len(column_families)
            for left, right in product(row_families, column_families):
                if not subgroup_pass(finite_left[left], finite_right[right], inverse):
                    continue
                counts['subgroup survivors'] += 1
                tiles_for_word = relative_tiles(left, right)
                if tiles_for_word in checked:
                    continue
                checked.add(tiles_for_word)
                counts['unique exact templates'] += 1
                if left not in cached_left:
                    cached_left[left] = modes_exact(left, exact, False)
                if right not in cached_right:
                    cached_right[right] = modes_exact(right, exact, True)
                terms = terms_exact(cached_left[left], cached_right[right])
                solution = solver['solve'](terms, 2)
                if not solution:
                    counts['exact empty'] += 1
                    continue
                counts['exact nonempty'] += 1
                for _, (origin, basis) in solution:
                    counts[f'solution rank {len(basis)}'] += 1
                    for exponents in solver['points_on_family'](origin, basis, SLOPES):
                        counts['free candidate checks'] += 1
                        assert not solver['evaluation'](terms, exponents)
                        w = solver['expanded_word'](tiles_for_word, exponents)
                        candidate = CANDIDATE(w)
                        assert (not candidate) == solver['SINGLE']['fixed_by_shear'](w)
                        if candidate:
                            assert solver['witness'](tiles_for_word, exponents, True)
                            counts['witnesses'] += 1
    counts.setdefault('witnesses', 0)
    print(f'Radius {radius}: {len(tiles):,} endpoint representatives and {len(tiles)**2:,} families per side.')
    print(dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tile-radius', type=int, default=2)
    args = parser.parse_args()
    if args.tile_radius < 0:
        parser.error('tile radius must be nonnegative')
    peripheral['exact_checks']()
    solver['SINGLE']['algebra_checks']()
    subgroup_prerequisites()
    inverse = inverse_table(SUBGROUP_FIELD)
    calibrate(inverse)
    search(args.tile_radius, inverse)


if __name__ == '__main__':
    main()
