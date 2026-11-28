"""Exact five-edge search with one two-power vertex pivot and three single-power pivots."""

import argparse
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

from residue_filter import fifth_residues, ResidueFilter
from remove_trivial_factors import remove_content, remove_factors

sys.path.append(str(Path(__file__).resolve().parents[1] / "fold-one-pivot-pairing"))

from affine_support import outer
from five_edge_powers import MUL, ONE, POWER_MODES, S, STABLE, UNIT, possible_lattice


def shape_table():
    for signs in product((-1, 1), repeat=5):
        if sum(signs) != 1:
            continue
        changes = tuple(a != b for a, b in zip(signs, signs[1:]))
        for double in range(4):
            options = []
            for i, (sign, change) in enumerate(zip(signs, changes)):
                if i == double:
                    options.append((('a', 'c'), ('c', 'a')))
                elif change:
                    options.append((('a' if sign > 0 else 'c',),))
                else:
                    options.append((('a',), ('c',)))
            for pivots in product(*options):
                tokens = [signs[0]]
                required = []
                used = 0
                for i, pivot in enumerate(pivots):
                    tokens.extend(2 if g == 'a' else 3 for g in pivot)
                    if i == double or changes[i]:
                        required.extend(range(used, used+len(pivot)))
                    used += len(pivot)
                    tokens.append(signs[i+1])
                assert used == 5 and len(tokens) == 10
                yield signs, pivots, tuple(tokens), tuple(required)


SHAPES = tuple(shape_table())
assert len(SHAPES) == sum((4+sum(x != y for x, y in zip(s, s[1:]))) *
    2**(4-sum(x != y for x, y in zip(s, s[1:])))
    for s in product((-1, 1), repeat=5) if sum(s) == 1)


def expansion(tokens):
    rows = {(): UNIT}
    for token in tokens:
        if token in STABLE:
            rows = {slope: MUL((row,), STABLE[token])[0] for slope, row in rows.items()}
        else:
            key = 'a' if token == 2 else 'c'
            rows = {old+(new,): MUL((row,), projector)[0]
                    for old, row in rows.items() for new, projector in POWER_MODES[key]}
        rows = {slopes: row for slopes, row in rows.items() if any(row)}
    return tuple((slopes, tuple(row[0].items())) for slopes, row in rows.items() if row[0])


def specialize_residues(raw, residues):
    terms = {}
    for slopes, polynomial in raw:
        sign = (-1)**sum(r for slope, r in zip(slopes, residues) if slope)
        offset = S['dot'](slopes, residues)
        linear = tuple(6*slope for slope in slopes)
        for degree, value in polynomial:
            terms[linear, degree+offset] = (sign*value,)
    return terms


def pairing_from_modes(raw, exponents):
    result = Counter()
    for slopes, polynomial in raw:
        sign = (-1)**(sum(n for slope, n in zip(slopes, exponents) if slope) % 2)
        offset = S['dot'](slopes, exponents)
        for degree, coefficient in polynomial:
            result[degree+offset] += sign*coefficient
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def folding_word(signs, pivots, exponents):
    RED = outer['RED']
    powers = iter(exponents)
    word = (2*signs[0],)
    for i, pivot in enumerate(pivots):
        for generator in pivot:
            g = (1,) if generator == 'a' else (-2,1,2)
            word += S['power'](g, next(powers))
        word += (2*signs[i+1],)
    return RED(word)


def calibrate():
    from check_double_cosets import stable_length
    pairing = outer['pairing']
    rng = Random(20261128)
    count = 0
    for signs, pivots, tokens, needed in SHAPES:
        raw = expansion(tokens)
        for _ in range(3):
            exponents = tuple(rng.choice((-2,-1,1,2)) if i in needed else rng.randrange(-2,3)
                              for i in range(5))
            w = folding_word(signs, pivots, exponents)
            assert stable_length(w) == 5, (signs, pivots, exponents, w)
            normalized = pairing_from_modes(raw, exponents)
            exact = S['MUL'](((normalized,),), (({0:-1, 1:-1},),))[0][0]
            assert exact == pairing(w,1), (signs, pivots, exponents)
            count += 1
    print(f'Calibrated {count} shape/exponent cases against exact Laurent multiplication.')


def verify_witness(shape, residues, raw, lattice):
    from check_double_cosets import stable_length
    BUR, COMM, FOLD, ID, INV, RED, SUBST, candidate, pairing = (
        outer[name] for name in ('BUR', 'COMM', 'FOLD', 'ID', 'INV', 'RED', 'SUBST', 'candidate', 'pairing')
    )

    signs, pivots, _, needed = shape
    origin, basis = lattice
    for m in range(len(basis)*len(needed)+1):
        direction = tuple(m**(i+1) for i in range(len(basis)))
        k = S['add'](origin, S['combine'](direction, basis, len(origin)))
        powers = tuple(6*x+r for x,r in zip(k,residues))
        if all(powers[i] for i in needed):
            break
    else:
        raise AssertionError('Could not sample an admissible lattice point.')

    assert not pairing_from_modes(raw, powers)
    word = folding_word(signs, pivots, powers)
    assert stable_length(word) == 5 and not pairing(word, 1)
    folding = candidate(word, 1)
    assert folding
    w = SUBST(word, FOLD)
    artin = RED(COMM((1,), w+(1,)+INV(w)))
    assert BUR(artin) == BUR(SUBST(folding, FOLD)) == ID
    print('WITNESS', {'powers': powers, 'word': word, 'folding_commutator': folding,
                     'artin_commutator': artin}, flush=True)


def solve(path, shard, shards, fifth_path, start, stop, filter_children, factor, jet_certificates):
    allowed = None if fifth_path is None else fifth_residues(fifth_path, start, stop, shard, shards)
    if jet_certificates:
        from heavy_jet_check import verify
        excluded = verify()
    else:
        excluded = set()
    counts = Counter()
    previous = None
    with path.open() as stream:
        for line in stream:
            id_, *residues = map(int, line.split())
            assert 0 <= id_ < len(SHAPES) and len(residues) == 5
            if id_ in excluded or id_ % shards != shard or not start <= id_ < stop:
                continue
            if id_ != previous:
                previous = id_
                _, _, tokens, needed = SHAPES[id_]
                raw = expansion(tokens)
                if factor:
                    raw, _, _ = remove_content(raw)
                    raw, _ = remove_factors(raw, needed)
                fifth = None if allowed is None else ResidueFilter(allowed.get(id_, {}))
                print('shape', id_, dict(counts), flush=True)
            terms = specialize_residues(raw, residues)
            counts['finite field survivors'] += 1
            witness = possible_lattice(terms, tuple(residues), needed, counts, 6, fifth, filter_children)
            if witness is not None:
                verify_witness(SHAPES[id_], residues, raw, witness)
                return 1
    print('terminal', shard, dict(counts), flush=True)
    return 0


def validate_sieve(path, count):
    rng = Random(6741)
    modulus = 1009
    z = next(z for z in range(2, modulus) if (z*z+z+1) % modulus == 0)
    values = z, pow(z,-1,modulus), -z, -pow(z,-1,modulus)
    expected = set()
    selected = sorted(rng.sample(range(len(SHAPES)), count))
    for id_ in selected:
        raw = expansion(SHAPES[id_][2])
        tables = [{slopes: sum(c*pow(t,d,modulus) for d,c in poly) % modulus
                   for slopes,poly in raw} for t in values]
        for residues in product(range(6), repeat=5):
            if all(sum(c*(-1)**(sum(r for s,r in zip(slopes,residues) if s)%2)*
                       pow(t,S['dot'](slopes,residues),modulus) for slopes,c in table.items())
                   % modulus == 0 for t,table in zip(values,tables)):
                expected.add((id_,*residues))
    actual = {item for line in path.read_text().splitlines() if (item:=tuple(map(int,line.split())))[0] in selected}
    assert actual == expected
    print(f'Validated the native sieve on all {count*6**5} residues of {count} shapes.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--shapes',action='store_true')
    parser.add_argument('--calibrate',action='store_true')
    parser.add_argument('--solve',type=Path)
    parser.add_argument('--validate',type=Path)
    parser.add_argument('--shard',type=int,default=0)
    parser.add_argument('--shards',type=int,default=1)
    parser.add_argument('--fifth',type=Path)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--stop',type=int,default=len(SHAPES))
    parser.add_argument('--filter-children',action='store_true')
    parser.add_argument('--factor',action='store_true')
    parser.add_argument('--jet-certificates', action='store_true')
    args = parser.parse_args()
    if args.shapes:
        for id_,(_,_,tokens,_) in enumerate(SHAPES):
            print(id_, *tokens)
    if args.calibrate:
        calibrate()
    if args.validate:
        validate_sieve(args.validate, 2)
    if args.solve:
        raise SystemExit(solve(args.solve,args.shard,args.shards,args.fifth,args.start,args.stop,args.filter_children,args.factor,args.jet_certificates))
