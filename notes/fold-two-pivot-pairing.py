"""Decide one-reversal paths with two nonzero vertex powers."""

from argparse import ArgumentParser
from collections import Counter
from functools import reduce
from itertools import product
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().with_name("fold-one-pivot-pairing")))
from five_edge_powers import (A, B, BI, DOT, MUL, ONE, S, UNIT, binary_evaluation,
                               cyclotomic_constraints, equalities, impose)

add_poly = S["polynomial_add"]
dot, unit = S["dot"], S["unit"]
identity = ((ONE, {}, {}), ({}, ONE, {}), ({}, {}, ONE))
lam, mu = {1: -1}, {-1: -1}

def scale(factor, matrix):
    return tuple(tuple(DOT((factor,), (x,)) for x in row) for row in matrix)

def subtract_scalar(matrix, scalar):
    return tuple(tuple(add_poly(x, scalar, -1) if i == j else x
                       for j, x in enumerate(row)) for i, row in enumerate(matrix))

projectors = (
    (0, scale(add_poly(lam, mu, -1), MUL(subtract_scalar(B, lam), subtract_scalar(B, mu)))),
    (1, scale(add_poly(mu, ONE, -1), MUL(subtract_scalar(B, ONE), subtract_scalar(B, mu)))),
    (-1, scale(add_poly(ONE, lam, -1), MUL(subtract_scalar(B, ONE), subtract_scalar(B, lam)))),
)
def quotient(numerator, divisor):
    if not numerator:
        return {}
    rem, result = numerator.copy(), {}
    lower, high = min(numerator), max(divisor)
    while rem:
        upper = max(rem)
        assert upper - lower >= high - min(divisor)
        coeff, rest = divmod(rem[upper], divisor[high])
        assert not rest
        monomial = {upper-high: coeff}
        result.update(monomial)
        rem = add_poly(rem, DOT((divisor,), (monomial,)), -1)
    return result

divisor = add_poly(lam, mu, -1)
projectors = tuple((slope, tuple(tuple(quotient(p, divisor) for p in row) for row in matrix))
                  for slope, matrix in projectors)
denominator = DOT((add_poly(ONE, lam, -1),), (add_poly(ONE, mu, -1),))


def stable_power(exponent):
    value = tuple(tuple({} for _ in range(3)) for _ in range(3))
    for slope, projection in projectors:
        degree = slope * exponent
        shifted = scale({degree: (-1)**(degree % 2)}, projection)
        value = tuple(tuple(add_poly(x, y) for x, y in zip(r, s)) for r, s in zip(value, shifted))
    return value


def calibrate_projectors():
    assert stable_power(0) == scale(denominator, identity)
    for slope, projection in projectors:
        eigenvalue = {slope: (-1)**(slope % 2)}
        assert MUL(B, projection) == scale(eigenvalue, projection)
    for exponent in range(-3, 4):
        expected = reduce(MUL, [B if exponent >= 0 else BI] * abs(exponent), identity)
        assert stable_power(exponent) == scale(denominator, expected)

def support(negative_middle, height):
    terms = Counter()
    for (i, X), (j, Y), (k, Z) in product(projectors, repeat=3):
        for (m, P), (n, Q) in product(A, repeat=2):
            polynomial = reduce(MUL, (X, P, Y, Q, Z), (UNIT,))[0][0]
            slopes = (i-j, k-j, m, n) if negative_middle else (j-i, k-i, m, n)
            constant = height * (j if negative_middle else i)
            for degree, coefficient in polynomial.items():
                terms[slopes, degree+constant] += (-1 if constant % 2 else 1) * coefficient
    return {key: value for key, value in terms.items() if value}

def modulus_support(support, residues, modulus):
    return {(tuple(modulus*x for x in slope), degree+dot(slope, residues)):
             ((-1 if dot(slope, residues) % 2 else 1) * coefficient,)
            for (slope, degree), coefficient in support.items()}

def constraints_at_root(terms, powers):
    axes = len(powers[0])
    size = 4
    total = [0]*axes
    derivative = [[0]*(size+1) for _ in range(axes)]
    for (slope, degree), (coefficient,) in terms.items():
        first = powers[(degree-1) % len(powers)]
        for axis in range(axes):
            total[axis] += coefficient * powers[degree % len(powers)][axis]
            for i, x in enumerate(slope + (degree,)):
                derivative[axis][i] += coefficient * first[axis] * x
    return None if any(total) else [(tuple(row[:-1]), -row[-1]) for row in derivative]

def possible_lattice(terms, residues, modulus, counts):
    origin = (0,)*4
    basis = tuple(unit(4, i) for i in range(4))
    necessary = []
    if modulus % 6 == 0:
        equations = cyclotomic_constraints(terms, 4)
        if equations is None:
            counts["third/sixth root rejection"] += 1
            return None
        necessary += equations
    if modulus % 4 == 0:
        equations = constraints_at_root(terms, ((1,0),(0,1),(-1,0),(0,-1)))
        if equations is None:
            counts["fourth root rejection"] += 1
            return None
        necessary += equations
    for normal, rhs in necessary:
        reduced = tuple(dot(normal, v) for v in basis)
        target = rhs - dot(normal, origin)
        if not any(reduced):
            if target:
                counts["incompatible jet equations"] += 1
                return None
            continue
        partial = impose(terms, origin, basis, reduced, target)
        if partial is None:
            counts["incompatible jet equations"] += 1
            return None
        terms, origin, basis = partial

    seen = set()

    def visit(terms, origin, basis):
        counts["support nodes"] += 1
        current = tuple(modulus*x + r for x, r in zip(origin, residues))
        for i, value in enumerate(current):
            if (value < 1 if i < 2 else value == 0) and all(v[i] == 0 for v in basis):
                return None
        if current[0] + current[1] < 3 and all(v[0]+v[1] == 0 for v in basis):
            return None
        if not terms:
            return current, basis
        if len(basis) >= 2:
            state = (origin, basis)
            if state in seen:
                return None
            seen.add(state)
        relations = sorted(equalities(terms, modulus))
        if len(basis) == 1 and relations:
            values = binary_evaluation(terms)
            if values:
                def maybe_zero(relation):
                    _, rhs = relation
                    lowest = min(a*rhs for a in values)
                    return max(a*rhs-lowest for a in values) > 20000 or not sum(
                        c << (a*rhs-lowest) for a, c in values.items())
                relations = [equation for equation in relations if maybe_zero(equation)]
        for normal, rhs in relations:
            choice = impose(terms, origin, basis, normal, rhs)
            if choice is not None:
                result = visit(*choice)
                if result is not None:
                    return result
        return None

    return visit(terms, origin, basis)

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--modulus", type=int, choices=(2, 6, 12), default=12)
    parser.add_argument("--negative-middle", action="store_true")
    parser.add_argument("--height", type=int, choices=(-1, 1), default=1)
    args = parser.parse_args()
    calibrate_projectors()
    coefficients = support(args.negative_middle, args.height)
    for v, w, m, n in product((1,2), (1,2), (-1,1), (-1,1)):
        exact = reduce(MUL, (
            stable_power(v if args.negative_middle else args.height-v-w),
            (({-m:(-1)**(m % 2)}, {}, {}), ({}, {m:(-1)**(m % 2)}, {}), ({}, {}, ONE)),
            stable_power(args.height-v-w if args.negative_middle else v),
            (({-n:(-1)**(n % 2)}, {}, {}), ({}, {n:(-1)**(n % 2)}, {}), ({}, {}, ONE)),
            stable_power(w)), (UNIT,))[0][0]
        actual = S['evaluation'](modulus_support(coefficients, (v,w,m,n), args.modulus), (0,)*4)
        assert {degree: c for (_, degree), (c,) in actual.items()} == exact
    print(len(coefficients), "affine terms, calibrated 16 paths", flush=True)
    counts = Counter()
    for residues in product(range(args.modulus), repeat=4):
        terms = modulus_support(coefficients, residues, args.modulus)
        result = possible_lattice(terms, residues, args.modulus, counts)
        if result is not None:
            print("POSSIBLE ZERO", residues, result, dict(counts), flush=True)
            raise SystemExit(1)
        counts["residue classes excluded"] += 1
        if counts["residue classes excluded"] % 4096 == 0:
            print(dict(counts), flush=True)
    assert counts["residue classes excluded"] == args.modulus**4
    print("ALL EXCLUDED", dict(counts), flush=True)

if __name__ == "__main__":
    main()
