"""Exact prefix, reciprocal-root, and finite checks for 2 <= |r| <= 7."""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
import sys

from flint import fmpz_poly


helpers = Path(__file__).resolve().parents[1] / "fold-seven-gap-three-two-finite-search"
sys.path.insert(0, str(helpers))
from laurent import add, multiply, norm, scale, shift
from scan_pairs import d, delta, factoring, screen
from solve_pair import Delta, expression, pin_power, poly


MULTIPLIER = fmpz_poly([1, -2, 1])
CUTS = {2: (34,33), 3: (40,38), 4: (35,38), 5: (51,58),
        6: (35,27), 7: (33,25)}


def coeffs(f):
    return tuple(map(int, f.coeffs()))


def sparse(f):
    return {i: c for i,c in enumerate(coeffs(f)) if c}


def weight(f):
    return sum(c*c for c in coeffs(f))


def reverse(f):
    return fmpz_poly(list(reversed(coeffs(f))))


def ordinary(f):
    return fmpz_poly([f.get(e,0) for e in range(min(f),max(f)+1)])


def normalized(a, b):
    return (coeffs(a), coeffs(b)) if a[0] > 0 else (coeffs(-a), coeffs(-b))


def failure_size(lags, maximum=48):
    """Find a finite Toeplitz submatrix that is not positive semidefinite."""
    matrix = [[Fraction(lags.get(abs(i-j),0)) for j in range(maximum)]
              for i in range(maximum)]
    for k in range(maximum):
        pivot = matrix[k][k]
        if pivot < 0:
            return k+1
        if pivot == 0:
            offdiagonal = next((j for j in range(k+1,maximum) if matrix[k][j]),None)
            if offdiagonal is not None:
                return offdiagonal+1
            continue
        for i in range(k+1,maximum):
            if matrix[k][i]:
                ratio = matrix[k][i] / pivot
                for j in range(i,maximum):
                    if matrix[k][j]:
                        entry = matrix[i][j] - ratio*matrix[k][j]
                        matrix[i][j] = matrix[j][i] = entry
    return None


def factor_pairs(U, V):
    content, factors = (U*V).factor()
    total = weight(U)+weight(V)
    target_norm = add(norm(sparse(U)),norm(sparse(V)))
    known = {normalized(U,V), normalized(V,U)}
    rejected = {}
    factor_powers = [[f**i for i in range(count+1)] for f,count in factors]
    for choice in product(*(range(len(powers)) for powers in factor_powers)):
        a, b = fmpz_poly([1]), fmpz_poly([content])
        for k, powers in zip(choice,factor_powers):
            a *= powers[k]
            b *= powers[-k-1]
        if weight(a)+weight(b) > total:
            continue
        pair = normalized(a,b)
        if pair in known:
            continue
        lags = add(target_norm,scale(norm(sparse(a)),-1),scale(norm(sparse(b)),-1))
        failure = failure_size(lags)
        assert failure is not None
        rejected[pair] = failure
    return known, rejected


def check_prefix(U, V, length):
    known, rejected = factor_pairs(U,V)
    limit = weight(U)+weight(V)
    target = coeffs(U*V)
    sign = target[0]
    assert sign in (-1,1)
    assert 2*length-1 >= U.degree()+V.degree()+max(rejected.values(),default=1)
    prefix = [((1,), (sign,), 2, 1, 1)]
    maximum = isqrt(limit-2)
    for j in range(1,length):
        next_prefix = []
        desired = target[j] if j < len(target) else 0
        for a,b,used,alen,blen in prefix:
            cross = sum(a[i]*b[j-i] for i in range(max(1,j+1-blen),min(j,alen)))
            for x in range(-maximum,maximum+1):
                y = desired-cross-sign*x
                cost = used+x*x+y*y
                if cost > limit:
                    continue
                new_a, new_b = a+(x,), b+(y,)
                next_alen, next_blen = (j+1 if x else alen), (j+1 if y else blen)
                silence = j+1-max(next_alen,next_blen)
                if silence:
                    rejected_at = rejected.get((new_a[:next_alen],new_b[:next_blen]))
                    if rejected_at is not None and silence >= rejected_at-1:
                        continue
                next_prefix.append((new_a,new_b,cost,next_alen,next_blen))
        prefix = next_prefix
    assert all(used==limit for _,_,used,_,_ in prefix)
    assert {(a[:alen],b[:blen]) for a,b,_,alen,blen in prefix} == known
    assert len(prefix) == 2


def check_unbounded():
    for r,(positive,negative) in CUTS.items():
        p = add(multiply(d,d),scale(shift(multiply(d,delta),r),-1))
        longer = MULTIPLIER*ordinary(scale(p,-1))
        shorter = MULTIPLIER*ordinary(delta)
        check_prefix(reverse(longer),shorter,positive)
        check_prefix(reverse(shorter),longer,negative)
        assert max(2*positive-r-8,2*negative-7) <= 110

        residual = add(norm(p),scale(norm(delta),-1))
        assert abs(residual[min(residual)]) == abs(residual[max(residual)]) == 1
        _, factors = factoring(residual)
        exterior_degrees = []
        for f,_ in factors:
            factor = poly(expression(f))
            if not factor.is_cyclotomic:
                exterior_degrees.append(factor.degree())
                assert pin_power(expression(p)/Delta,factor,1) is None
        assert exterior_degrees == [{2:14,3:16,4:18,5:20,6:22,7:18}[r]]
        print(f"r={r}: prefix cutoffs {(positive,negative)}; no noncyclotomic reciprocal roots.")


def check_finite():
    pairs = [(r,c) for r in CUTS for c in range(-110,111)]
    with ProcessPoolExecutor(max_workers=2) as workers:
        for result, survivors, _ in workers.map(screen,pairs,chunksize=16):
            assert result["pairs"] == 1 and not survivors
    assert len(pairs) == 1326
    print("All 1,326 finite pairs satisfy the exact exclusions.")


if __name__ == "__main__":
    check_unbounded()
    check_finite()
