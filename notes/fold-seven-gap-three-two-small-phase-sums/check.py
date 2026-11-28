"""Replay the fixed phase-sum certificates with exact integer and rational arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
from sys import path

from flint import fmpz_poly

path.insert(0, str(Path(__file__).resolve().parent.parent / 'fold-seven-gap-three-two-finite-search'))
from scan_pairs import add, d, delta, factoring, multiply, norm, scale, screen, shift
from solve_pair import Delta, dd, expression, pin_power, poly, z


# Half lengths for the positive and negative r tails, respectively.
HALF_LENGTHS = {2: (21, 21), 3: (38, 38), 4: (27, 28),
                5: (28, 32), 6: (24, 22), 7: (23, 23)}
WEIGHTS = {2: 22, 3: 26, 4: 24, 5: 22, 6: 18, 7: 18}


def coefficients(polynomial):
    return tuple(map(int, polynomial.coeffs()))


def reverse(polynomial):
    return fmpz_poly(list(reversed(polynomial.coeffs())))


def endpoint_blocks(k, direction):
    variable = fmpz_poly([0, 1])
    linear = variable + 1
    third = variable**2 + variable + 1
    fourth = variable**2 + 1
    multiplier = (variable - 1)**2
    C = linear**2 * fourth * (variable**(k-1) * third - 1)
    D = third**2
    if direction > 0:
        return reverse(multiplier * C), -multiplier * D
    return reverse(-multiplier * reverse(C)), multiplier * D


def correlation(values, lag):
    return sum(a*b for a, b in zip(values, values[lag:]))


def first_bad_minor(correlations, limit=10):
    """Find a leading Toeplitz matrix which fails positive semidefiniteness."""
    matrix = [[Fraction(correlations[abs(i-j)]) for j in range(limit)]
              for i in range(limit)]
    for k in range(limit):
        pivot = matrix[k][k]
        if pivot < 0:
            return k+1
        if pivot == 0:
            for j in range(k+1, limit):
                if matrix[k][j]:
                    return j+1
            continue
        for i in range(k+1, limit):
            if matrix[k][i]:
                factor = matrix[k][i] / pivot
                for j in range(i, limit):
                    matrix[i][j] -= factor * matrix[k][j]
                    matrix[j][i] = matrix[i][j]
    raise AssertionError('No Toeplitz certificate for a wrong endpoint partition')


def endpoint_partitions(U, V, budget):
    target = U*V
    content, factors = target.factor()
    powers = [[factor**i for i in range(multiplicity+1)]
              for factor, multiplicity in factors]
    u, v = coefficients(U), coefficients(V)
    wanted = {(u, v), (coefficients(V[0]*V), coefficients(V[0]*U))}
    matched = set()
    rejected = {}
    lag_correlations = [correlation(u, lag) + correlation(v, lag) for lag in range(10)]
    for selection in product(*(range(len(group)) for group in powers)):
        A, B = fmpz_poly([1]), fmpz_poly([content])
        for i, group in zip(selection, powers):
            A *= group[i]
            B *= group[-i-1]
        if A[0] < 0:
            A, B = -A, -B
        a, b = coefficients(A), coefficients(B)
        if correlation(a, 0) + correlation(b, 0) > budget:
            continue
        assert a[0] == 1 and b[0] == v[0] and A*B == target
        if (a, b) in wanted:
            matched.add((a, b))
        else:
            remaining = [value - correlation(a, lag) - correlation(b, lag)
                         for lag, value in enumerate(lag_correlations)]
            rejected[a, b] = first_bad_minor(remaining)
    assert matched == wanted
    return matched, rejected


def check_prefixes(k, direction, half_length):
    U, V = endpoint_blocks(k, direction)
    u, v = coefficients(U), coefficients(V)
    budget = correlation(u, 0) + correlation(v, 0)
    assert budget == WEIGHTS[k] and u[0] == 1 and v[0] == -direction
    allowed, rejected = endpoint_partitions(U, V, budget)
    assert all(correlation(a, 0) + correlation(b, 0) == budget for a, b in allowed)
    largest_test = max(rejected.values())
    assert 2*half_length - 1 - U.degree() - V.degree() >= largest_test
    assert half_length >= max(len(u), len(v))
    target = coefficients(U*V)
    # Keep both padded prefixes and their trimmed lengths.
    states = [((1,), (v[0],), 2, 1, 1)]
    for j in range(1, half_length):
        expanded = []
        desired = target[j] if j < len(target) else 0
        for a, b, cost, la, lb in states:
            cross = sum(a[i]*b[j-i] for i in range(max(1, j-lb+1), min(j, la)))
            cap = isqrt(budget-cost)
            for x in range(-cap, cap+1):
                y = desired - cross - v[0]*x
                total = cost + x*x + y*y
                if total > budget:
                    continue
                aa, bb = a+(x,), b+(y,)
                ma = j+1 if x else la
                mb = j+1 if y else lb
                bad_size = rejected.get((aa[:ma], bb[:mb]))
                if bad_size is not None and j+1-max(ma, mb) >= bad_size-1:
                    continue
                expanded.append((aa, bb, total, ma, mb))
        states = expanded
    assert len(states) == len(allowed)
    assert {(a[:la], b[:lb]) for a, b, _, la, lb in states} == allowed
    print(f'k={k} direction={direction:+d} weight={budget} half={half_length} '
          f'wrong partitions={len(rejected)} largest PSD test={largest_test}')


def root_of_unity_order(P):
    variable = poly(z)
    power = one = poly(1)
    # phi(n)^2/n >= 1/2 by multiplying the contributions of prime powers.
    for order in range(1, 2*P.degree()**2+1):
        power = (power*variable).rem(P)
        if power == one:
            return order
    return None


def check_reciprocal(k):
    d_squared = multiply(d, d)
    factor_norm = norm(add({0: 1}, shift(d, k)))
    H = add(multiply(d_squared, d_squared),
            scale(multiply(multiply(delta, delta), factor_norm), -1))
    assert abs(H[max(H)]) == abs(H[min(H)]) == 1
    degrees, torsion = [], []
    content, factors = factoring(H)
    assert abs(content) == 1
    for factor, multiplicity in factors:
        P = poly(expression(factor))
        order = root_of_unity_order(P)
        if order is not None:
            torsion.append((order, multiplicity))
        else:
            assert abs(P.LC()) == abs(P.TC()) == 1
            assert pin_power(dd**2 / (Delta*(dd+z**(-k))), P, 1) is None
            degrees.append(P.degree())
    assert torsion == {4: [(5, 1)], 6: [(5, 1)], 7: [(7, 1)]}.get(k, [])
    print(f'k={k} reciprocal degrees={degrees} torsion={torsion} non-torsion hits=0')


def check_finite(k, positive, negative):
    lower = k+8-2*negative
    upper = 2*positive-9
    counts = Counter()
    for r in range(lower, upper+1):
        statistics, survivors, _ = screen((r, k-r))
        assert not survivors, (r, k-r, survivors)
        counts.update(statistics)
    print(f'k={k} finite r={lower}..{upper} counts={dict(counts)}')
    return counts


def main():
    totals = Counter()
    for k, (positive, negative) in HALF_LENGTHS.items():
        check_prefixes(k, 1, positive)
        check_prefixes(k, -1, negative)
        check_reciprocal(k)
        totals.update(check_finite(k, positive, negative))
    assert totals['pairs'] == 527 and totals['both nonunit'] == 12
    print('total', dict(totals))


if __name__ == '__main__':
    main()
