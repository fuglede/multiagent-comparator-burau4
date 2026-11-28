"""Meet in the middle on exact area-normalized peripheral row families."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations_with_replacement, product
from pathlib import Path
from runpy import run_path
from struct import Struct, iter_unpack
from subprocess import PIPE, Popen

affine = run_path(str(Path(__file__).with_name("affine_peripheral_search.py")))
previous = affine["previous"]
BUR, MUL, SUBSTITUTE, FOLD = (affine[name] for name in ("BUR", "MUL", "SUBSTITUTE", "FOLD"))
REDUCE, INVERSE, L = (affine[name] for name in ("REDUCE", "INVERSE", "PERIPHERAL"))
P, Q, D = (affine[name] for name in ("P", "Q", "D"))
POLY_ADD = previous["add"]
CANONICAL = previous["canonical"]
FIRST_MODULUS = 65521
SECOND_MODULUS = 1_000_000_007
SECOND_PARAMETER = 5
SLOPES = tuple(product((-1, 1), repeat=2))


def signature(word):
    x = y = area = 0
    for letter in word:
        if abs(letter) == 1:
            x += letter
        else:
            change = letter // 2
            y += change
            area += x * change
    return x, y, area


def sixth_root(modulus):
    for base in range(2, modulus):
        root = pow(base, (modulus - 1) // 6, modulus)
        if (root * root - root + 1) % modulus == 0:
            assert pow(root, 3, modulus) == modulus - 1 and pow(root, 6, modulus) == 1
            return root
    raise ValueError("No primitive sixth root found.")


def eval_poly(poly, point, modulus):
    return sum(c * pow(point, power, modulus) for power, c in poly.items()) % modulus


def eval_matrix(matrix, point, modulus):
    return tuple(tuple(eval_poly(entry, point, modulus) for entry in row) for row in matrix)


def row_product(left, right, modulus):
    return tuple(sum(a * b for a, b in zip(left, column)) % modulus for column in zip(*right))


def matrix_product(left, right, modulus):
    return tuple(row_product(row, right, modulus) for row in left)


def row_scale(scale, vector, modulus):
    return tuple(scale * value % modulus for value in vector)


def shift(poly, degree):
    return {power + degree: coefficient for power, coefficient in poly.items()}


@dataclass(frozen=True, slots=True)
class Family:
    prefix: tuple
    suffix: tuple
    area: int
    key: tuple
    origin: tuple
    direction: tuple
    base_coset: tuple


def prepare(tile_radius):
    tiles = [w for w in previous["words"](tile_radius) if CANONICAL(w) == w]
    matrices = {word: BUR(SUBSTITUTE(word, FOLD)) for word in tiles}
    root = sixth_root(FIRST_MODULUS)
    first = {w: eval_matrix(m, root, FIRST_MODULUS) for w, m in matrices.items()}
    second = {w: eval_matrix(m, SECOND_PARAMETER, SECOND_MODULUS) for w, m in matrices.items()}
    p, q = (eval_matrix(mode, SECOND_PARAMETER, SECOND_MODULUS) for mode in (P, Q))
    second_components = {
        word: tuple(matrix_product(mode, matrix, SECOND_MODULUS) for mode in (p, q))
        for word, matrix in second.items()
    }
    signatures = {word: signature(word) for word in tiles}
    buckets = defaultdict(list)
    for u, v in product(tiles, repeat=2):
        x, y, area = signatures[u]
        x1, y1, area1 = signatures[v]
        area += area1 + x * y1
        primary_scale = pow(root, 4 * area, FIRST_MODULUS)
        primary = row_product(first[u][2], first[v], FIRST_MODULUS)
        key = (x + x1, y + y1, *row_scale(primary_scale, primary, FIRST_MODULUS))
        secondary_scale = pow(SECOND_PARAMETER, 4 * area, SECOND_MODULUS)
        origin, direction = tuple(
            row_scale(secondary_scale, row_product(second[u][2], matrix, SECOND_MODULUS),
                      SECOND_MODULUS)
            for matrix in second_components[v]
        )
        family = Family(u, v, area, key, origin, direction, CANONICAL(REDUCE(u + v)))
        buckets[key].append(family)
    return tiles, matrices, buckets, root


def cross(left, right, modulus):
    return tuple((left[i] * right[j] - left[j] * right[i]) % modulus
                 for i, j in ((0, 1), (0, 2), (1, 2)))


def incidence(left, right):
    """A rank, or None when the two affine lines cannot meet in the field."""
    p = left.direction
    q = tuple(-x % SECOND_MODULUS for x in right.direction)
    displacement = tuple((right.origin[i] - left.origin[i]) % SECOND_MODULUS for i in range(3))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        minor = (p[i]*q[j]-p[j]*q[i]) % SECOND_MODULUS
        if not minor:
            continue
        x_num = (displacement[i]*q[j]-displacement[j]*q[i]) % SECOND_MODULUS
        y_num = (p[i]*displacement[j]-p[j]*displacement[i]) % SECOND_MODULUS
        if not x_num or not y_num:
            return None  # Inserted Laurent powers are units.
        k = 3-i-j
        if (displacement[k]*minor-p[k]*x_num-q[k]*y_num) % SECOND_MODULUS:
            return None
        return 2
    if not any(p) and not any(q):
        return 0 if not any(displacement) else None
    direction = p if any(p) else q
    return 1 if not any(cross(direction, displacement, SECOND_MODULUS)) else None


def exact_components(family, matrices):
    u, v = family.prefix, family.suffix
    return tuple(tuple(shift(entry, 4 * family.area)
                       for entry in MUL((matrices[u][2],), MUL(mode, matrices[v]))[0])
                 for mode in (P, Q))


def difference_terms(left, right):
    lo, ld = left
    ro, rd = right
    zero = tuple(POLY_ADD(x,y,-1) for x,y in zip(lo,ro))
    backwards = tuple({k:-c for k,c in entry.items()} for entry in rd)
    terms = {}
    for mode, vector in zip(((0,0),(6,0),(0,6)), (zero,ld,backwards)):
        for exponent in set().union(*(entry.keys() for entry in vector)):
            terms[mode,exponent] = tuple(entry.get(exponent,0) for entry in vector)
    return terms


def pair_word(left, right, m, n):
    return REDUCE(left.prefix + affine["POWER"](L,m) + left.suffix
                  + INVERSE(right.suffix) + affine["POWER"](L,-n) + INVERSE(right.prefix))


def evaluate_family(components, parameter):
    return tuple(POLY_ADD(o,shift(d,6*parameter)) for o,d in zip(*components))


def calibrate():
    assert signature(L) == (0,0,1)
    tiles, matrices, buckets, root = prepare(1)
    entries = [(f,exact_components(f,matrices)) for bucket in buckets.values() for f in bucket]
    parameters = (-2,-1,0,1,2)
    evaluations = {}
    for family, part in entries:
        for m in parameters:
            word = REDUCE(family.prefix + affine["POWER"](L,m) + family.suffix)
            assert signature(word)[2] == family.area + m
            direct = affine["ROW"](word)
            expected = tuple(shift(affine["DOT"]((entry,),(D,)),4*(family.area+m)) for entry in direct)
            assert expected == evaluate_family(part,m)
            assert tuple(eval_poly(p,root,FIRST_MODULUS) for p in expected) == row_scale(
                eval_poly(D,root,FIRST_MODULUS),family.key[2:],FIRST_MODULUS)
            assert tuple(eval_poly(p,SECOND_PARAMETER,SECOND_MODULUS) for p in expected) == tuple(
                (p+pow(SECOND_PARAMETER,6*m,SECOND_MODULUS)*q)%SECOND_MODULUS
                for p,q in zip(family.origin,family.direction))
            evaluations[family,m] = expected
    checks = 0
    for (left, left_components), (right, right_components) in combinations_with_replacement(entries, 2):
        solutions = affine["solve"](difference_terms(left_components, right_components), 2)
        for m, n in product(parameters, repeat=2):
            equal = evaluations[left, m] == evaluations[right, n]
            assert equal == any(affine["lies_in_span"]((m, n, 1), key) for key, _ in solutions)
            if equal:
                assert left.key == right.key and incidence(left, right) is not None
                w = pair_word(left, right, m, n)
                assert not any(affine["ROW"](w)[:2])
            checks += 1
    print(f"Calibrated 125 exact family expansions and {checks:,} bounded parameter comparisons.")


def python_incidence_pairs(entries):
    for left, right in combinations_with_replacement(entries, 2):
        rank = incidence(left, right)
        if rank is not None:
            yield left, right, rank


def native_incidence_pairs(entries, binary):
    count_format, match_format = Struct("@N"), Struct("@III")
    payload = [str(len(entries))]
    payload.extend(" ".join(map(str, family.origin + family.direction)) for family in entries)
    output, _ = binary.communicate(("\n".join(payload) + "\n").encode("ascii"))
    if binary.returncode or len(output) < count_format.size:
        raise RuntimeError("Native incidence checker failed.")
    count, = count_format.unpack_from(output)
    matches = output[count_format.size:]
    if len(matches) != count * match_format.size:
        raise RuntimeError("Native incidence checker returned an invalid match list.")
    for i, j, rank in iter_unpack(match_format.format, matches):
        yield entries[i], entries[j], rank


def check_native(buckets, binary):
    for entries in buckets.values():
        direct = list(python_incidence_pairs(entries))
        with Popen([binary], stdin=PIPE, stdout=PIPE) as process:
            assert direct == list(native_incidence_pairs(entries, process))


def search(tile_radius, binary):
    tiles, matrices, buckets, root = prepare(tile_radius)
    counts = Counter()
    for entries in buckets.values():
        polynomials = {}
        counts["primary pairs"] += len(entries)*(len(entries)+1)//2
        if binary:
            with Popen([binary], stdin=PIPE, stdout=PIPE) as process:
                matches = list(native_incidence_pairs(entries, process))
        else:
            matches = python_incidence_pairs(entries)
        for left, right, rank in matches:
            counts["secondary pairs"] += 1
            counts[f"rank {rank}"] += 1
            if rank == 2 and left.base_coset == right.base_coset:
                # Laurent directions are independent since their reductions are.
                # The known (0,0) collision is therefore the only solution.
                counts["unique known zero"] += 1
                continue
            for family in (left, right):
                if family not in polynomials:
                    polynomials[family] = exact_components(family, matrices)
            terms = difference_terms(polynomials[left], polynomials[right])
            solution = affine["solve"](terms, 2)
            if not solution:
                counts["exact empty"] += 1
                continue
            counts["solved nonempty pairs"] += 1
            for _, (origin, basis) in solution:
                counts[f"zero family dimension {len(basis)}"] += 1
                for m, n in affine["points_on_family"](origin, basis, SLOPES):
                    counts["free candidate checks"] += 1
                    assert not affine["evaluation"](terms, (m, n))
                    word = pair_word(left, right, m, n)
                    if not affine["DISK_CANDIDATE"](word):
                        continue
                    operands = left.prefix, REDUCE(left.suffix + INVERSE(right.suffix)), INVERSE(right.prefix)
                    assert affine["witness"](operands, (m, -n), False)
                    counts["witnesses"] += 1
    for key in ("witnesses","exact empty","unique known zero"):
        counts.setdefault(key,0)
    print(f"Tile radius {tile_radius}: {len(tiles):,} endpoint representatives, {len(tiles)**2:,} families,")
    print(f"{len(buckets):,} buckets, largest bucket {max(map(len,buckets.values()))}, sixth root {root}.")
    print(dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tile-radius", type=int, default=3)
    parser.add_argument("--incidence-binary", type=lambda path: str(Path(path).resolve()))
    args = parser.parse_args()
    if args.tile_radius < 0:
        parser.error("tile radius must be nonnegative")
    previous["exact_checks"]()
    affine["SINGLE"]["algebra_checks"]()
    calibrate()
    if args.incidence_binary:
        check_native(prepare(min(3, args.tile_radius))[2], args.incidence_binary)
        print("Cross-checked every native incidence match at tile radius up to 3.")
    search(args.tile_radius, args.incidence_binary)


if __name__ == "__main__":
    main()
