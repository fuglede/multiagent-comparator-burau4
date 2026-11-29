"""Solve periodic folding-word row and single-entry tests over the Laurent ring."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import reduce
from itertools import product
from pathlib import Path
from runpy import run_path

notes = Path(__file__).resolve().parent
periodic = run_path(str(notes / "fold-periodic-reflection-blocks.py"))
spans = run_path(str(notes / "fold-periodic-entry-tests/periodic_spans.py"))
row_check = run_path(str(notes / "fold-projective-row.py"))
entry_check = run_path(str(notes / "single-entry-search.py"))
affine = periodic["affine"]
add, neg, multiply, identity, matrix, expand = (
    periodic[key] for key in ("add", "neg", "multiply", "identity", "matrix", "expanded")
)
choices = tuple(tile for tile in periodic["pairs"] + periodic["triples"] if tile < tile[::-1])
peripheral = "201"


def project_row(row, mode):
    first, middle, last = row
    if mode == "entry":
        return (first,)
    return first, add(middle, neg(last))


def project(m, mode):
    return project_row(tuple(add(a, b) for a, b in zip(m[1], m[2])), mode)


def exponent_coordinates(word):
    a = b = 0
    for index, letter in enumerate(word):
        sign = 1 if index % 2 == 0 else -1
        if letter == "1":
            a += sign
        elif letter == "2":
            b -= sign
    return a, b


def linear_values(word, mode):
    a, b = exponent_coordinates(word)
    if len(word) % 2:
        # Multiplication by the peripheral triple leaves the row test invariant.
        assert mode == "row"
        a -= 1
        b += 1
    exponent_values = (b,) if mode == "entry" else (a, b)
    return exponent_values + tuple(
        sum(degree * coefficient for degree, coefficient in poly.items())
        for poly in project(matrix(word), mode)
    )


def initial_lattice(tiles, residues, size, mode):
    origin = (0,) * size
    basis = tuple(affine["unit"](size, i) for i in range(size))
    bare = expand(tiles, residues, origin)
    if any(sum(poly.values()) for poly in project(matrix(bare), mode)):
        return None
    constant = linear_values(bare, mode)
    columns = [tuple(a - b for a, b in zip(linear_values(expand(tiles, residues, v), mode), constant))
               for v in basis]
    for index, row in enumerate(zip(*columns)):
        normal = tuple(affine["dot"](row, direction) for direction in basis)
        rhs = -constant[index] - affine["dot"](row, origin)
        if not any(normal):
            if rhs:
                return None
            continue
        answer = affine["integer_hyperplane"](normal, rhs)
        if answer is None:
            return None
        point, directions = answer
        origin = affine["add"](origin, affine["combine"](point, basis, size))
        basis = tuple(affine["combine"](direction, basis, size) for direction in directions)
    return origin, basis


def laurent_terms(tiles, residues, mode):
    blocks = [((None, matrix(tile)),) if residue is None else periodic["projectors"](tile)[0]
              for tile, residue in zip(tiles, residues)]
    components = [defaultdict(dict) for _ in project(identity, mode)]
    def accumulate(index, row, slopes, shift, sign):
        if index == len(blocks):
            for component, poly in zip(components, project_row(row, mode)):
                if poly:
                    shifted = periodic["translate"](poly, shift, sign)
                    component[slopes] = add(component[slopes], shifted)
            return
        residue = residues[index]
        for eigenvalue, factor in blocks[index]:
            next_row = multiply((row,), factor)[0]
            if not any(next_row):
                continue
            if residue is None:
                accumulate(index + 1, next_row, slopes, shift, sign)
            else:
                coefficient, degree = eigenvalue
                accumulate(index + 1, next_row, slopes + (2 * degree,),
                           shift + residue * degree, sign * coefficient ** residue)

    accumulate(0, ({}, {0: 1}, {0: 1}), (), 0, 1)
    terms = [periodic["cancel_common_roots"](component) for component in components]
    keys = set().union(*(component.keys() for component in terms))
    return {key: tuple(component.get(key, (0,))[0] for component in terms) for key in keys}


def families(tiles, residues, size, mode):
    lattice = initial_lattice(tiles, residues, size, mode)
    if lattice is None:
        return
    origin, basis = lattice
    terms = affine["restrict"](laurent_terms(tiles, residues, mode), origin, basis)
    for _, (point, directions) in periodic["solve_affine"](terms, len(basis)):
        yield (affine["add"](origin, affine["combine"](point, basis, size)),
               tuple(affine["combine"](direction, basis, size) for direction in directions))


def reduce_colors(word):
    stack = []
    for color in word:
        if stack and color == stack[-1]:
            stack.pop()
        else:
            stack.append(color)
    return "".join(stack)


def shear(tile):
    letters = ("010", "0", "2")
    return reduce_colors(letter for color in tile for letter in letters[int(color)])


def conjugating_prefix(word):
    left, right = 0, len(word)
    while right - left > 1 and word[left] == word[right - 1]:
        left += 1
        right -= 1
    return word[:left], word[left:right]


def trivial_result(tiles, residues, parameters, mode):
    inverse = tuple(tile[::-1] for tile in reversed(tiles))
    if mode == "row":
        commutator = tiles + (peripheral,) + inverse + (peripheral[::-1],)
        parities = residues + (None,) + residues[::-1] + (None,)
    else:
        output, parity = [], []
        for tile, residue in zip(tiles, residues):
            transformed = shear(tile)
            if residue is None:
                output.append(transformed)
                parity.append(None)
                continue
            prefix, core = conjugating_prefix(transformed)
            if prefix:
                output.append(prefix)
                parity.append(None)
            output.append(core)
            parity.append(residue)
            if prefix:
                output.append(prefix[::-1])
                parity.append(None)
        commutator = tuple(output) + inverse
        parities = tuple(parity) + residues[::-1]
    length, _ = spans["reduce_blocks"](commutator, parities, parameters + parameters[::-1])
    return length == 0


def multiply_two(a, b):
    return (a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3],
            a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3])


def eigenvalue_class(word):
    reflections = tuple((3 * j, -9 * j * j - 1, 1, -3 * j) for j in range(3))
    a, _, _, d = reduce(multiply_two, (reflections[int(c)] for c in word), (1, 0, 0, 1))
    return (11, 38, 54, 407).index(abs(a + d))


def shear_samples(point, directions, tiles):
    if not directions:
        yield point
        return
    slopes = set()
    for periods in (tiles, tuple(shear(tile) for tile in tiles)):
        classes = tuple(eigenvalue_class(tile) for tile in periods)
        for exponents in product((-1, 0, 1), repeat=len(tiles)):
            slopes.add(tuple(tuple(sum(direction[i] * exponents[i]
                                      for i in range(len(tiles)) if classes[i] == kind)
                                  for direction in directions) for kind in range(4)))
    tries = 1 + len(slopes) ** 2 * len(directions)
    for seed in range(1, tries + 1):
        coefficients = tuple(seed ** i for i in range(len(directions)))
        projected = {tuple(affine["dot"](component, coefficients) for component in slope)
                     for slope in slopes}
        if len(projected) == len(slopes):
            break
    else:
        raise AssertionError("No separating direction for the auxiliary eigenvalue slopes")
    delta = affine["combine"](coefficients, directions, len(point))
    for j in range(len(slopes)):
        yield tuple(x + j * y for x, y in zip(point, delta))


def as_folding(word):
    assert len(word) % 2 == 0
    first, second = ((), (1,), (-2,)), ((), (-1,), (2,))
    return entry_check["reduce_word"](letter for a, b in zip(word[::2], word[1::2])
                                      for letter in first[int(a)] + second[int(b)])


def replay_candidate(tiles, residues, parameters, mode):
    word = expand(tiles, residues, parameters)
    assert not any(project(matrix(word), mode))
    if mode == "row":
        folded = as_folding(word + (peripheral if len(word) % 2 else ""))
        assert row_check["check_pair"](folded, ()) == "witness"
        return row_check["free_candidate"](folded)
    folded = as_folding(word)
    assert entry_check["exact_entry"](folded) == {}
    candidate = entry_check["candidate_word"](folded)
    assert candidate
    entry_check["check_candidate"](folded, candidate)
    return candidate


def templates(count, mode, *, cal=False):
    for tiles in product(choices, repeat=count):
        for residues in product((0, 1), repeat=count):
            if mode == "row":
                tails = (None,) if cal else (None, "0", "1", "2")
            elif sum(len(tile) * residue for tile, residue in zip(tiles, residues)) % 2 == 1:
                tails = ("0", "1", "2")
            else:
                tails = (None,)
            for tail in tails:
                if tail is None:
                    yield tiles, residues
                else:
                    yield tiles + (tail,), residues + (None,)


def calibrate(mode):
    checked = 0
    for tiles, residues in templates(2, mode, cal=True):
        lattices = [affine["rref"]([point + (1,)] + [d + (0,) for d in directions])
                    for point, directions in families(tiles, residues, 2, mode)]
        for point in product(range(-2, 3), repeat=2):
            word = expand(tiles, residues, point)
            exact = not any(project(matrix(word), mode))
            assert exact == any(affine["lies_in_span"](point + (1,), key) for key in lattices)
            if mode == "entry":
                folded = as_folding(word)
                assert exact == (entry_check["exact_entry"](folded) == {})
                assert trivial_result(tiles, residues, point, mode) == (
                    not entry_check["candidate_word"](folded))
            elif exact:
                assert trivial_result(tiles, residues, point, mode)
            checked += 1
    print(f"Checked {checked} bounded cases for the {mode} test.", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("row", "entry"))
    parser.add_argument("blocks", choices=(2, 3, 4, 5), type=int)
    parser.add_argument("--interval", nargs=2, type=int, metavar=("START", "STOP"))
    args = parser.parse_args()
    calibrate(args.mode)
    collection = tuple(templates(args.blocks, args.mode))
    start, stop = args.interval if args.interval is not None else (0, len(collection))
    if not 0 <= start < stop <= len(collection):
        parser.error(f"Require a nonempty interval in [0,{len(collection)}].")
    print(f"Checking templates {start} through {stop - 1} of {len(collection)}.", flush=True)
    samples = periodic["sample_family"] if args.mode == "row" else shear_samples
    counts = Counter()
    for index, (tiles, residues) in enumerate(collection[start:stop], start):
        counts["templates"] += 1
        blocks = tuple(tile for tile, residue in zip(tiles, residues) if residue is not None)
        for base, directions in families(tiles, residues, args.blocks, args.mode):
            counts["families"] += 1
            for point in samples(base, directions, blocks):
                counts["samples"] += 1
                if not trivial_result(tiles, residues, point, args.mode):
                    print("Candidate", tiles, residues, point, flush=True)
                    witness = replay_candidate(tiles, residues, point, args.mode)
                    names = {letter: name for name, letter in entry_check["SYMBOLS"].items()}
                    print("WITNESS", "".join(names[letter] for letter in witness), flush=True)
                    return
        if (index - start + 1) % 64 == 0:
            print("progress", index + 1, dict(counts), flush=True)
    print("finished", dict(counts), flush=True)


if __name__ == "__main__":
    main()
