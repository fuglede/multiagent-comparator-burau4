#!/usr/bin/env python3
"""Uniform degree certificate for six-pair half-turn folding words."""
from itertools import product

# Numerators of the two eigenbasis transition matrices, denominator 1+t.
P = (
    ({0:1},{0:1,2:1},{0:-1}),
    ({1:1},{1:1,2:-1},{0:1}),
    ({2:-1},{1:1,3:1},{0:1}),
)
Q = (
    ({1:1},{1:1,-1:1},{-1:-1}),
    ({0:1},{0:1,-1:-1},{-1:1}),
    ({1:-1},{2:1,0:1},{1:1}),
)
TERMS = tuple(product(range(3), repeat=8))


def weak(s, A):
    matrix = []
    for m, n in product(range(3), repeat=2):
        entry = {}
        for k, l in product(range(3), repeat=2):
            left, right = (k-1) * s, (l-1) * A
            sign = (-1) ** ((abs(k-1)*s + abs(l-1)*A) % 2)
            for u,v,w in product(P[m][k].items(), Q[k][l].items(), P[l][n].items()):
                power, coeff = u[0]+v[0]+w[0]+left+right, u[1]*v[1]*w[1]*sign
                entry[power] = entry.get(power,0) + coeff
        matrix.append({power: c for power,c in entry.items() if c})
    return tuple(tuple(matrix[3*i + j] for j in range(3)) for i in range(3))


def entry_degree(matrix, denominator):
    return tuple(tuple(max(p) - denominator if p else None for p in row) for row in matrix)


def scores(A, s):
    """Upper degrees of the grouped rational terms at B=1 and v=s+1."""
    v = s + 1
    C, D = entry_degree(P, 1), entry_degree(Q, 1)
    edges = (entry_degree(weak(-s, A), 3), D, C, D,
             entry_degree(weak(s, -A), 3), D, C, D)
    exponents = (-A-1, v, 2*A+1, s+v, A+1, -v, -2*A-1, -s-v)
    scores = {}
    for term in TERMS:
        transition = [matrix[term[i]][term[(i+1)%8]] for i, matrix in enumerate(edges)]
        if None in transition:
            continue
        scores[term] = sum(transition) + sum((mode - 1)*n for mode, n in zip(term, exponents))
    return scores


def verify_uniform():
    desired = (0, 2, 2, 2, 2, 0, 0, 0)

    def compare(A, s):
        values = scores(A, s)
        maximum = values[desired]
        assert maximum > 0
        assert all(score < maximum for term, score in values.items() if term != desired)
        return values

    def check_ray(A, s, step_A, step_s):
        left = compare(A, s)
        right = compare(A + step_A, s + step_s)
        assert left.keys() == right.keys()
        slope = right[desired] - left[desired]
        assert slope >= 0
        assert all(right[term] - score <= slope for term, score in left.items())

    for A, s in product(range(1, 28), repeat=2):
        if min(A, s) < 10:
            compare(A, s)
    check_ray(10, 10, 1, 0)
    check_ray(10, 10, 0, 1)
    for fixed in range(1, 10):
        check_ray(28, fixed, 1, 0)
        check_ray(fixed, 28, 0, 1)
    print("Unique positive-degree grouped trace term on the entire parameter domain")


if __name__ == '__main__':
    verify_uniform()
