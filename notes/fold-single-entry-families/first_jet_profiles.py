"""Precompute integral first jets for the affine families."""

import single_family_pairs as base

s = base.solver


def values(matrix, point, derivative=False):
    lines = []
    for row in matrix:
        entries = []
        for polynomial in row:
            total = 0
            for power, coefficient in polynomial.items():
                if derivative:
                    coefficient *= power
                    power -= 1
                total += coefficient * (point if power % 2 else 1)
            entries.append(total)
        lines.append(tuple(entries))
    return tuple(lines)


def row_times(row, matrix):
    return tuple(s['dot'](row, column) for column in zip(*matrix))


def jets(prepared, family, column):
    result = []
    for point, d, d_prime, matrices, derivatives, p in prepared:
        u, v = family
        if column:
            u, v = base.INVERSE(v), base.INVERSE(u)
            right0, right_prime = base.first_column(matrices[v]), base.first_column(derivatives[v])
            value = tuple(s['dot'](line, right0) for line in matrices[u])
            left_prime = tuple(s['dot'](line, right0) for line in derivatives[u])
            right_prime = tuple(s['dot'](line, right_prime) for line in matrices[u])
            projected = tuple(s['dot'](line, right0) for line in p)
            slope = tuple(s['dot'](line, projected) for line in matrices[u])
        else:
            left0, prime = matrices[u][2], derivatives[u][2]
            value = row_times(left0, matrices[v])
            left_prime, right_prime = row_times(prime, matrices[v]), row_times(left0, derivatives[v])
            slope = row_times(row_times(left0, p), matrices[v])
        result.append((tuple(d*x for x in value),
                       tuple(d*(a+b)+d_prime*x for a,b,x in zip(left_prime,right_prime,value)),
                       tuple(6*point*x for x in slope)))
    return tuple(result)


def first_jet(left, right):
    origin, basis = (0,0), ((1,0),(0,1))
    for (r, rd, rm), (c, cd, cn) in zip(left, right):
        if s['dot'](r,c):
            return None
        normal = s['dot'](rm,c), s['dot'](r,cn)
        rhs = -s['dot'](rd,c)-s['dot'](r,cd)
        restricted = tuple(s['dot'](normal,v) for v in basis)
        target = rhs - s['dot'](normal,origin)
        if not any(restricted):
            if target:
                return None
            continue
        cut = s['integer_hyperplane'](restricted,target)
        if cut is None:
            return None
        start, directions = cut
        origin = s['add'](origin,s['combine'](start,basis,2))
        basis = tuple(s['combine'](direction,basis,2) for direction in directions)
    return origin,basis
