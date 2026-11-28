"""Decide the normalized pairing for selected five-stable-letter power families."""

import argparse
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from runpy import run_path

S = run_path(str(Path(__file__).with_name('affine_support.py')))
MUL, DOT = S['MUL'], S['DOT']
ONE, ZERO = {0: 1}, {}
UNIT = (ONE, ZERO, ZERO)
s = {-1: 1, 1: 1}
p = {-1: 1, 0: -1, 1: 1}
q = {0: 1, 1: -1}
bar_q = {-1: -1, 0: 1}
s_bar_q = DOT((s,), (bar_q,))
neg_p = {k: -v for k,v in p.items()}
B = ((ZERO,p,s_bar_q),(ONE,ZERO,ZERO),(ZERO,q,neg_p))
BI = ((ZERO,ONE,ZERO),(p,ZERO,s_bar_q),(q,ZERO,neg_p))
STABLE = {1: B, -1: BI}
PROJECTORS = ((slope, tuple(tuple(ONE if i==j==column else ZERO for j in range(3))
                            for i in range(3))) for column,slope in enumerate((-1,1,0)))
A = tuple(PROJECTORS)
C = tuple((slope,MUL(MUL(BI,P),B)) for slope,P in A)
POWER_MODES = {'a': A, 'c': C}


def coefficients(signs, pivots, parity):
    rows = {(): MUL((UNIT,),STABLE[signs[0]])[0]}
    for i, (pivot, odd) in enumerate(zip(pivots, parity)):
        next_rows = {}
        if pivot:
            modes = POWER_MODES[pivot]
        else:
            modes = ((0, ((ONE,ZERO,ZERO),(ZERO,ONE,ZERO),(ZERO,ZERO,ONE))),)
        for exponents,row in rows.items():
            for slope, projection in modes:
                row_after = MUL((row,),MUL(projection,STABLE[signs[i+1]]))[0]
                if any(row_after):
                    next_rows[exponents+(slope,)] = row_after
        rows = next_rows
    result = {}
    for slopes,row in rows.items():
        sign = (-1)**sum(odd for odd,slope in zip(parity,slopes) if slope)
        shift = sum(odd*slope for odd,slope in zip(parity,slopes))
        variable_slopes = tuple(2*slope for slope,pivot in zip(slopes,pivots) if pivot)
        for degree,coefficient in row[0].items():
            result[variable_slopes,degree+shift] = (sign*coefficient,)
    return result


def equalities(terms,modulus):
    by_residue = defaultdict(list)
    sizes = Counter()
    for (slope,degree),(coefficient,) in terms.items():
        sign = coefficient>0
        by_residue[degree%modulus,sign].append((slope,degree))
        sizes[slope,degree%modulus,sign] += 1
    anchor,degree = min(terms,key=lambda pair:
        len(by_residue[pair[1]%modulus,terms[pair][0]<0])
        -sizes[pair[0],pair[1]%modulus,terms[pair][0]<0])
    relations = set()
    for slope,other in by_residue[degree%modulus,terms[anchor,degree][0]<0]:
        if slope == anchor:
            continue
        relation = S['primitive_equation'](tuple(x-y for x,y in zip(slope,anchor)),degree-other)
        if relation is not None:
            relations.add(relation)
    return relations


def binary_evaluation(terms):
    """Evaluate the slope coefficient polynomials at 2, times one common power."""
    bottom = min(degree for _,degree in terms)
    values = defaultdict(int)
    for ((slope,),degree),(coefficient,) in terms.items():
        values[slope] += coefficient << (degree-bottom)
    return {slope:value for slope,value in values.items() if value}


def restrict_scalar(terms, origin, basis):
    """Substitute affine parameters into a single Laurent coefficient."""
    projected = {}
    result = {}
    for (slope, degree), (coefficient,) in terms.items():
        change = projected.get(slope)
        if change is None:
            change = tuple(S['dot'](slope, v) for v in basis), S['dot'](slope, origin)
            projected[slope] = change
        next_slope, shift = change
        key = (next_slope, degree + shift)
        result[key] = result.get(key, 0) + coefficient
    return {key: (value,) for key, value in result.items() if value}


CYCLOTOMIC_POWERS = (
    ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)),
    ((1,0),(0,1),(-1,-1)),
)


def cyclotomic_constraints(terms,size):
    equations = []
    for powers in CYCLOTOMIC_POWERS:
        value = [0]*2
        derivative = [[0]*(size+1) for _ in range(2)]
        for (slope,degree),(coefficient,) in terms.items():
            constant = powers[degree%len(powers)]
            first = powers[(degree-1)%len(powers)]
            for axis in range(2):
                value[axis] += coefficient*constant[axis]
                for i,factor in enumerate(slope):
                    derivative[axis][i] += coefficient*first[axis]*factor
                derivative[axis][size] += coefficient*first[axis]*degree
        if any(value):
            return None
        equations.extend((tuple(row[:size]),-row[size]) for row in derivative)
    return equations


def possible_lattice(terms, residues, required, counts, modulus=2, fifth=None, filter_children=False):
    size = len(residues)
    origin = (0,)*size
    basis = tuple(S['unit'](size,i) for i in range(size))
    necessary = S['specialized_constraints'](terms,size)
    if necessary is None:
        return None
    if modulus == 6:
        cyclotomic = cyclotomic_constraints(terms,size)
        if cyclotomic is None:
            counts['cyclotomic value rejects'] += 1
            return None
        necessary += cyclotomic
    for normal,rhs in necessary:
        reduced = tuple(S['dot'](normal,v) for v in basis)
        target = rhs-S['dot'](normal,origin)
        if not any(reduced):
            if target:
                return None
            continue
        partial = S['integer_hyperplane'](reduced, target)
        if partial is None:
            return None
        start, directions = partial
        origin = S['add'](origin, S['combine'](start, basis, size))
        basis = tuple(S['combine'](v, basis, size) for v in directions)

    if fifth is not None and not fifth.allows(residues, origin, basis):
        counts['fifth root lattice rejects'] += 1
        return None

    seen = set()
    if fifth is not None and not filter_children:
        fifth = None

    def admissible(origin, basis):
        return all(modulus*origin[i]+residues[i] or any(v[i] for v in basis) for i in required)

    def child(terms, origin, basis, normal, rhs):
        start, directions = S['integer_hyperplane'](normal, rhs)
        next_origin = S['add'](origin, S['combine'](start, basis, size))
        next_basis = tuple(S['combine'](v, basis, size) for v in directions)
        if not admissible(next_origin, next_basis):
            return None
        if fifth is not None and not fifth.allows(residues, next_origin, next_basis):
            counts['fifth root support rejects'] += 1
            return None
        return visit(restrict_scalar(terms, start, directions), next_origin, next_basis)

    def visit(terms,origin,basis):
        counts['support nodes'] += 1
        if not terms:
            return origin,basis
        if len(basis)>=2:
            key = origin,basis
            if key in seen:
                return None
            seen.add(key)
        relations = equalities(terms,modulus)
        if len(basis)==1 and relations:
            values_at_two = binary_evaluation(terms)
            for (_,),z in relations:
                if values_at_two:
                    least = min(slope*z for slope in values_at_two)
                    # An exceptionally large shift can fall back to Laurent arithmetic.
                    if max(slope*z-least for slope in values_at_two)<=20000 and sum(
                        value << (slope*z-least) for slope,value in values_at_two.items()):
                        continue
                candidate = child(terms, origin, basis, (1,), z)
                if candidate is not None:
                    return candidate
            return None
        for normal,rhs in sorted(relations):
            candidate = child(terms, origin, basis, normal, rhs)
            if candidate is not None:
                return candidate
        return None

    if not admissible(origin, basis):
        return None
    return visit(restrict_scalar(terms,origin,basis),origin,basis)


def signs_and_pivots(max_reversals, continuation_powers):
    for signs in product((-1,1),repeat=5):
        if sum(signs)!=1:
            continue
        changes = tuple(a!=b for a,b in zip(signs,signs[1:]))
        if sum(changes)>max_reversals:
            continue
        options = [((('a' if sign>0 else 'c'),) if change else
                   ('a','c') if continuation_powers else (None,))
                   for sign,change in zip(signs,changes)]
        for pivots in product(*options):
            yield signs,pivots,changes


def search(max_reversals, continuation_powers, modulus, only_pattern):
    counts = Counter()
    for signs,pivots,changes in signs_and_pivots(max_reversals,continuation_powers):
        if only_pattern is not None and ''.join('+' if sign>0 else '-' for sign in signs)!=only_pattern:
            continue
        used = [i for i,pivot in enumerate(pivots) if pivot]
        required = [position for position,slot in enumerate(used) if changes[slot]]
        profiles = {}
        for residues in product(range(modulus),repeat=len(used)):
            bits = tuple(residue%2 for residue in residues)
            if bits not in profiles:
                parity = [0]*4
                for i,bit in zip(used,bits):
                    parity[i] = bit
                profiles[bits] = coefficients(signs,pivots,parity)
            terms = profiles[bits]
            if modulus == 6:
                offset = tuple(residue//2 for residue in residues)
                terms = {(tuple(3*x for x in slope),degree+S['dot'](slope,offset)): coefficient
                         for (slope,degree),coefficient in terms.items()}
            counts['residue cases'] += 1
            witness = possible_lattice(terms,residues,required,counts,modulus)
            if witness:
                print('POSSIBLE ZERO',signs,pivots,residues,witness,flush=True)
                return 1
        print('Excluded',signs,pivots,dict(counts),flush=True)
    print(dict(counts),flush=True)
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-reversals',type=int,default=2)
    parser.add_argument('--continuation-powers',action='store_true')
    parser.add_argument('--cyclotomic-jets',action='store_true')
    parser.add_argument('--pattern')
    args = parser.parse_args()
    raise SystemExit(search(args.max_reversals,args.continuation_powers,6 if args.cyclotomic_jets else 2,args.pattern))
