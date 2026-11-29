"""Calibrate the modular sweep and check every modular survivor over Z[t,t^-1]."""

from argparse import ArgumentParser
from collections import Counter
from functools import reduce
from itertools import product
from math import comb, gcd, isqrt
from pathlib import Path
from runpy import run_path
from subprocess import check_output

PARSER = ArgumentParser(description=__doc__)
PARSER.add_argument("sweep", type=Path, help="compiled native replay")
PARSER.add_argument("logs", type=Path, nargs="*", help="completed output files from one sweep")
PARSER.add_argument("--repository", type=Path, default=Path(__file__).resolve().parents[2])
PARSER.add_argument("--indexed", action="store_true", help="calibrate indexed suffix joins")
PARSER.add_argument("--wide-index", type=int, choices=(22, 24),
                    help="calibrate the specified wide index on archived survivor shards")
PARSER.add_argument("--height-split", action="store_true",
                    help="compare the same shards with three separate cutoff height ranges")
PARSER.add_argument("--moments", action="store_true", help="verify the logged height-moment screen")
PARSER.add_argument("--height-residue", action="store_true", help="verify the logged sixth-root screen")
PARSER.add_argument("--necklaces", action="store_true", help="validate the rotational quotient")
PARSER.add_argument("--prefix-depth", type=int, help="require all binary prefix shards at this depth")
PARSER.add_argument("--parameter", type=int, help="check the logged survivor residue at this value")
PARSER.add_argument("--prime", type=int, choices=(998244353, 2147483647), default=998244353,
                    help="field used by the logged sweep")
ARGS = PARSER.parse_intermixed_args()
if ARGS.prefix_depth is not None and (not ARGS.necklaces or ARGS.prefix_depth < 0):
    PARSER.error("--prefix-depth requires necklace logs and a nonnegative depth")
if ARGS.indexed and not ARGS.moments:
    PARSER.error("--indexed requires --moments")
if ARGS.wide_index is not None and not ARGS.indexed:
    PARSER.error("--wide-index requires --indexed")
if ARGS.height_split and ARGS.wide_index is None:
    PARSER.error("--height-split requires --wide-index")
if ARGS.moments and not ARGS.necklaces:
    PARSER.error("--moments requires necklace logs")
if ARGS.height_residue and not ARGS.moments:
    PARSER.error("--height-residue requires --moments")
SWEEP = ARGS.sweep.resolve()
PRIME = 998244353
ARITH = run_path(str(ARGS.repository / "notes" / "modular-witnesses.py"))
multiply = ARITH["multiply"]
burau = ARITH["burau"]
free_reduce = ARITH["reduce_word"]
inverse = ARITH["inverse"]
identity = ARITH["IDENTITY"]
zero, one, t, u = ARITH["ZERO"], ARITH["ONE"], ARITH["T"], ARITH["T_INV"]


def add(*polynomials):
    coefficients = Counter()
    for polynomial in polynomials:
        coefficients.update(polynomial)
    return {power: value for power, value in coefficients.items() if value}


def neg(polynomial):
    return {power: -coefficient for power, coefficient in polynomial.items()}


s = add(t, u)
p = add(s, neg(one))
q = add(one, neg(t))
qb = add(one, neg(u))
sqb = ARITH["dot"]((s,), (qb,))
generators = (
    ((zero, one, zero), (one, zero, zero), (zero, zero, one)),
    ((zero, neg(u), zero), (neg(t), zero, zero), (zero, zero, one)),
    ((one, zero, zero), (zero, p, sqb), (zero, q, neg(p))),
)
fold = {1: (3, -1), 2: (2, 3, -1, -2)}
fold.update({-letter: inverse(word) for letter, word in tuple(fold.items())})


def laurent_trace(word):
    matrix = reduce(multiply, (generators[int(symbol)] for symbol in word), identity)
    return add(*(matrix[i][i] for i in range(3)))


def half_word(word):
    assert len(word) % 2 == 1
    letters = (0, 1, -2)
    return free_reduce(
        letters[int(symbol)] * (1 if i % 2 == 0 else -1)
        for i, symbol in enumerate(word)
        if symbol != "0"
    )


def height_moments(word):
    labels = []
    height = 0
    for letter in half_word(word):
        if abs(letter) == 1:
            labels.append((height, letter))
        else:
            height += 1 if letter > 0 else -1
    return tuple(sum(m * (2*h - height)**k for h, m in labels) for k in (1, 3))


def height_residues(word):
    exponent = height = 0
    totals = [[0, 0, 0] for _ in range(4)]
    for letter in half_word(word):
        if abs(letter) == 1:
            right = exponent - (letter < 0)
            for index, label in enumerate((height, height + right, height - right)):
                totals[index][label % 3] += letter
            exponent += letter
        else:
            step = letter // 2
            totals[3][exponent % 3] += step
            height += step
    ends = (height, height + exponent - 1, height - exponent + 1, exponent)
    return tuple(row[0] - row[r] if r else row[1] - row[2]
                 for row, r in zip(totals, (end % 3 for end in ends)))


def unit_pair_sum(word):
    odd = [color for color in "012" if word.count(color) % 2]
    if len(odd) != 1:
        return None
    pair = [color for color in "012" if color != odd[0]]
    remaining = [color for color in word if color in pair]
    return sum((-1)**i for i, color in enumerate(remaining) if color == pair[1])


def unit_pair_area(word):
    odd = [color for color in "012" if word.count(color) % 2]
    if len(odd) != 1:
        return None
    a, b = [tuple(c for c in "012" if c != excluded)
            for excluded in "012" if excluded != odd[0]]
    x = y = area = 0
    sign_a = sign_b = 1
    for color in word:
        dx = sign_a if color == a[1] else 0
        dy = sign_b if color == b[1] else 0
        area += x * dy - y * dx
        x += dx
        y += dy
        if color in a:
            sign_a = -sign_a
        if color in b:
            sign_b = -sign_b
    return area


def calibrate_unit_jet():
    checked = second = 0
    for length in (1, 3, 5, 7, 9):
        for word in product("012", repeat=length):
            if any(a == b for a, b in zip(word, word[1:])):
                continue
            matrix = reduce(multiply, (generators[int(c)] for c in word), identity)
            trace_at_one = sum(sum(matrix[i][i].values()) for i in range(3))
            pair_sum = unit_pair_sum(word)
            if pair_sum is None:
                assert trace_at_one == -3
            else:
                assert trace_at_one == 1
                square = multiply(matrix, matrix)
                derivative_nonzero = any(
                    sum(d*c for d, c in entry.items()) for row in square for entry in row
                )
                assert (not derivative_nonzero) == (pair_sum == 0)
                if pair_sum == 0:
                    second_nonzero = any(
                        sum(d*d*c for d, c in entry.items()) for row in square for entry in row
                    )
                    assert (not second_nonzero) == (unit_pair_area(word) == 0)
                    second += 1
            checked += 1
    fixture = "0120120121021"
    assert height_moments(fixture) == (0, 0)
    assert unit_pair_sum(fixture) != 0 and laurent_trace(fixture) != {0: 1}
    fixture = "0120120210201"
    assert height_moments(fixture) == (0, 0) and unit_pair_sum(fixture) == 0
    assert unit_pair_area(fixture) == -8 and laurent_trace(fixture) != {0: 1}
    print(f"Checked the first and second derivatives on {checked} and {second}"
          " exact reflection products.")


def calibrate_sixth_root():
    powers = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))

    def contains_identity(matrix):
        return all(sum(c*powers[d % 6][j] for d, c in entry.items()) == int(i == k and j == 0)
                   for i, row in enumerate(matrix) for k, entry in enumerate(row)
                   for j in range(2))

    def derivative_zero(entry):
        return all(sum(d*c*powers[d % 6][j] for d, c in entry.items()) == 0
                   for j in range(2))

    checked = specialized_identity = 0
    for length in (1, 3, 5, 7, 9):
        for word in product("012", repeat=length):
            if any(a == b for a, b in zip(word, word[1:])):
                continue
            matrix = reduce(multiply, (generators[int(c)] for c in word), identity)
            square = multiply(matrix, matrix)
            residues = height_residues(word)
            assert all(derivative_zero(square[i][i]) for i in range(3)) == (residues[0] == 0)
            if contains_identity(square):
                assert all(derivative_zero(entry) for row in square for entry in row) == (not any(residues))
                specialized_identity += 1
            checked += 1
    fixture = "012012012012012010102010202021020201201"
    assert height_moments(fixture) == (0, 0)
    assert unit_pair_sum(fixture) == unit_pair_area(fixture) == 0
    assert height_residues(fixture)[0] == -9 and laurent_trace(fixture) != {0: 1}
    fixture = "012012012012012010120102102102101010201"
    assert height_moments(fixture) == (0, 0)
    assert unit_pair_sum(fixture) == unit_pair_area(fixture) == 0
    assert height_residues(fixture) == (0, 6, -3, 3) and laurent_trace(fixture) != {0: 1}
    print(f"Checked the diagonal sixth-root derivative on {checked} exact reflection products "
          f"and the full derivative on the {specialized_identity} specializing to identity.")


def calibrate_moments():
    cases = [(n, "") for n in range(3, 14, 2)]
    cases += [(23, prefix) for prefix in
              ("0000000000", "0000010010", "0001001001", "0101010101")]
    for prime in (998244353, 2147483647):
        field_args = ["--prime31"] if prime == 2147483647 else []
        for length, prefix in cases:
            arguments = [str(SWEEP), "1", str(length), "--necklaces", prefix, *field_args]
            before, count_before = parse_output(check_output(arguments, text=True))
            after, count_after = parse_output(check_output([*arguments, "--moments"], text=True))
            assert count_before[length][0] == count_after[length][0]
            assert set(after) == {
                word for word in before
                if height_moments(word) == (0, 0)
                and unit_pair_sum(word) == 0 and unit_pair_area(word) == 0
                and not any(height_residues(word))
            }
    print("Checked the moments, the two derivative screens at one, and the sixth-root screen in both fields.")


def exact_original_identity(word):
    half = half_word(word)
    candidate = free_reduce(half + tuple(-letter for letter in half))
    expanded = tuple(artin for letter in candidate for artin in fold[letter])
    return candidate, burau(expanded) == identity


def parse_output(output):
    candidates, tested = set(), {}
    for line in output.splitlines():
        kind, *fields = line.split()
        if kind == "candidate":
            candidates.add(fields[0])
        elif kind in {"length", "necklace"}:
            if kind == "necklace":
                assert fields.pop(0) == "length"
            length, label, total, survivor_label, survivor_count = fields
            assert label == "tested" and survivor_label == "survived"
            tested[int(length)] = (int(total), int(survivor_count))
        else:
            raise ValueError(line)
    assert Counter(map(len, candidates)) == Counter(
        {length: count for length, (_, count) in tested.items() if count}
    )
    return candidates, tested


def calibrate():
    assert all(PRIME % divisor for divisor in range(2, isqrt(PRIME) + 1))
    assert all(multiply(matrix, matrix) == identity for matrix in generators)
    assert laurent_trace("010") == one
    assert exact_original_identity("010") == ((), True)
    tested = []
    for length in (3, 5, 7, 9):
        for symbols in product("012", repeat=length - 1):
            word = "0" + "".join(symbols)
            if word[-1] != "0" and all(a != b for a, b in zip(word, word[1:])):
                exact = laurent_trace(word)
                candidate, is_identity = exact_original_identity(word)
                assert candidate
                assert (exact == one) == is_identity
                tested.append((word, exact))
    for value in (1, 2, 37, 53):
        native, counts = parse_output(check_output([SWEEP, str(value), "9"], text=True))
        direct = {word for word, trace in tested if sum(
            c * pow(value, degree, PRIME) for degree, c in trace.items()
        ) % PRIME == 1}
        assert direct == native
        assert sum(total for total, _ in counts.values()) == len(tested)
    print(f"Calibrated {len(tested)} exact trace and half-turn comparisons at four finite values.")


def necklace_count(length):
    # Burnside counts rotations of binary words of a fixed Hamming weight.
    total = 0
    for ones in range(length // 2 + 1):
        if (length - 2 * ones) % 3:
            continue
        for repeats in range(1, length + 1):
            if length % repeats or ones % repeats:
                continue
            rotations = sum(gcd(j, repeats) == 1 for j in range(repeats))
            total += rotations * comb(length // repeats, ones // repeats)
    assert total % length == 0
    return total // length


def calibrate_indexed():
    for field_args in ([], ["--prime31"]):
        arguments = [str(SWEEP), "1", "39", "--necklaces", "0000000000000000", *field_args, "--moments"]
        recursive, recursive_counts = parse_output(check_output(arguments, text=True))
        indexed, indexed_counts = parse_output(check_output([*arguments, "--indexed"], text=True))
        assert recursive_counts == indexed_counts
        assert set(indexed) == set(recursive)
        assert indexed
    print("Matched indexed suffix joins against the recursive length-39 calibration shard in both fields.")


def calibrate_wide_index(width, height_split=False):
    length = 2 * width - 1
    archive = Path(__file__).with_name(f"length{length}.tsv")
    prefixes = set()
    for row in archive.read_text().splitlines()[1:]:
        fields = row.split("\t")
        if len(fields) < 3 or fields[2] in {"", "-"}:
            continue
        for word in fields[2].split(","):
            colors = tuple(map(int, word))
            turns = tuple((b - a) % 3 - 1 for a, b in zip(colors, colors[1:] + colors[:1]))
            prefixes.add("".join(map(str, turns[:width - 1])))
    ordered = sorted(prefixes)
    selected = [ordered[i * (len(ordered) - 1) // 3] for i in range(4)]
    for flags in ([], ["--prime31"]):
        core = [str(SWEEP), "1", str(length)]
        direct = {
            prefix: parse_output(check_output(
                [*core, "--necklaces", prefix, *flags, "--moments"], text=True))
            for prefix in selected
        }
        assert any(candidates for candidates, _ in direct.values())
        def run_index(extra):
            output = check_output(
                [*core, "--indexed-batch", "4", *extra, *flags, "--moments", "--indexed"],
                input="\n".join(selected) + "\n", text=True,
            )
            result = {}
            for block in output.split("shard ")[1:]:
                prefix, records = block.split("\n", 1)
                assert prefix not in result
                result[prefix] = parse_output(records)
            assert result.keys() == direct.keys()
            return result

        if height_split:
            combined = {prefix: (set(), 0) for prefix in selected}
            for lower, upper in [(-width, -1), (0, 0), (1, width)]:
                batch = run_index(["--left-height", str(lower), str(upper)])
                for prefix, (candidates, tested) in batch.items():
                    words, count = combined[prefix]
                    assert not words.intersection(candidates)
                    for word in candidates:
                        left = word[:length-width+1]
                        height = sum((-1 if i % 2 == 0 else 1)
                                     for i, color in enumerate(left) if color == "2")
                        assert lower <= height <= upper
                    words.update(candidates)
                    combined[prefix] = (words, count + tested[length][0])
            index = {prefix: (words, {length: (count, len(words))})
                     for prefix, (words, count) in combined.items()}
        else:
            index = run_index([])
        assert index == direct
    print(f"Matched the packed width-{width} index with four direct length-{length} shards in both fields.")


def color_word(turns):
    color = 0
    colors = [str(color)]
    for turn in turns:
        color = (color + 1 + turn) % 3
        colors.append(str(color))
    assert color == 0
    return "".join(colors[:-1])


def calibrate_necklaces(value=1, prime=PRIME):
    field_args = ["--prime31"] if prime == 2147483647 else []
    for length in (3, 5, 7, 9, 11, 13):
        words = []
        for turns in product((0, 1), repeat=length):
            ones = sum(turns)
            if ones > length // 2 or (length - 2 * ones) % 3:
                continue
            if turns != min(turns[i:] + turns[:i] for i in range(length)):
                continue
            words.append(color_word(turns))
        native, counts = parse_output(
            check_output([SWEEP, str(value), str(length), "--necklaces", *field_args], text=True)
        )
        direct = {word for word in words if sum(
            c * pow(value, degree, prime) for degree, c in laurent_trace(word).items()
        ) % prime == 1}
        assert direct == native
        assert counts[length][0] == len(words) == necklace_count(length)
    print(f"Calibrated cyclic necklace enumeration through length 13 at {value} modulo {prime}.")


def check_shard(path, candidates, depth):
    prefix = path.stem.removeprefix("necklace-")
    assert path.name == f"necklace-{prefix}.txt"
    assert len(prefix) == depth and set(prefix) <= set("01")
    for word in candidates:
        assert word[0] == "0"
        turns = tuple((int(b) - int(a)) % 3 - 1 for a, b in zip(word, word[1:] + word[0]))
        assert set(turns) <= {0, 1} and sum(turns) <= len(turns) // 2
        assert turns == min(turns[i:] + turns[:i] for i in range(len(turns)))
        assert "".join(map(str, turns[:depth])) == prefix
    return prefix


def verify_files(paths, necklaces=False, prefix_depth=None, parameter=None, prime=PRIME,
                 moments=False, residue=False):
    per_length, survivors, prefixes = Counter(), set(), set()
    for path in paths:
        candidates, tested = parse_output(path.read_text())
        if prefix_depth is not None:
            prefix = check_shard(path, candidates, prefix_depth)
            assert prefix not in prefixes
            assert len(tested) == 1
            prefixes.add(prefix)
        assert not survivors.intersection(candidates)
        survivors.update(candidates)
        per_length.update({length: total for length, (total, _) in tested.items()})
    lengths = sorted(per_length)
    if prefix_depth is not None:
        assert len(lengths) == 1 and len(prefixes) == 2**prefix_depth
    assert lengths == list(range(lengths[0], lengths[-1] + 1, 2)), lengths
    for length, count in sorted(per_length.items()):
        if necklaces:
            assert count == necklace_count(length), (length, count, necklace_count(length))
            print(f"Length {length}: {count:,} canonical turn sequences.")
        else:
            assert count == (2**length - 2) // 3, (length, count)
    print(f"Screened {per_length.total():,} cyclically reduced odd words, "
          f"with {len(survivors):,} modular survivors.")
    kernel_count = 0
    for word in sorted(survivors):
        if moments:
            assert height_moments(word) == (0, 0)
            assert unit_pair_sum(word) == 0
            assert unit_pair_area(word) == 0
        if residue:
            assert not any(height_residues(word))
        exact = laurent_trace(word)
        if parameter is not None:
            assert sum(c * pow(parameter, degree, prime) for degree, c in exact.items()) % prime == 1
        candidate, is_identity = exact_original_identity(word)
        assert candidate
        assert (exact == one) == is_identity
        if is_identity:
            kernel_count += 1
            print("Laurent kernel candidate:", word, candidate)
    print(f"Exact Laurent kernel candidates: {kernel_count}")
    if kernel_count:
        raise SystemExit(1)


if __name__ == "__main__":
    calibrate()
    calibrate_necklaces()
    if ARGS.prime != PRIME:
        assert ARGS.parameter is not None
        assert all(ARGS.prime % divisor for divisor in range(2, isqrt(ARGS.prime) + 1))
        calibrate_necklaces(ARGS.parameter, ARGS.prime)
    if ARGS.moments:
        calibrate_unit_jet()
        calibrate_sixth_root()
        calibrate_moments()
    if ARGS.wide_index is not None:
        calibrate_wide_index(ARGS.wide_index, ARGS.height_split)
    elif ARGS.indexed:
        calibrate_indexed()
    if ARGS.logs:
        verify_files(ARGS.logs, necklaces=ARGS.necklaces,
                     prefix_depth=ARGS.prefix_depth, parameter=ARGS.parameter, prime=ARGS.prime,
                     moments=ARGS.moments, residue=ARGS.height_residue)
