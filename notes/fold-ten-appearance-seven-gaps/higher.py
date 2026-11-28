"""Sparse exact Laurent expressions and higher logarithmic derivatives."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import lcm

from linear import eliminate, primitive


DIMENSION = 10
CONST = (0,)*DIMENSION


def z(value, axis=0):
    return tuple(value if i==axis else 0 for i in range(DIMENSION))


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def neg(a):
    return tuple(-x for x in a)


def unit(exp=CONST):
    return {exp:1}


def poly(*terms):
    return {z(exponent):scalar for exponent,scalar in terms}


def matrix_mul(a,b):
    output = []
    for row in a:
        entries = []
        for col in zip(*b):
            value = Counter()
            for f,g in zip(row,col):
                for e,c in f.items():
                    for h,d in g.items():
                        value[add(e, h)] += c*d
            entries.append({exp: scalar for exp,scalar in value.items() if scalar})
        output.append(tuple(entries))
    return tuple(output)


def A(exp):
    return ((unit(neg(exp)),{},{}),({},unit(exp),{}),({},{},unit()))


def difference(f, g):
    terms = Counter(f)
    terms.subtract(g)
    return {e: c for e, c in terms.items() if c}


def bar(f):
    return {neg(e): c for e, c in f.items()}


def multiplication(a,b):
    out = Counter()
    for e,c in a.items():
        for f,d in b.items():
            out[add(e,f)] += c*d
    return {e:c for e,c in out.items() if c}


def equations(shape):
    S = (({},unit(),{}),(unit(),{},{}),({},{},unit()))
    T = ((unit(),{},{}),({},poly((1,-1),(0,-1),(-1,-1)),
                                  poly((1,-1),(0,-1),(-1,-1),(-2,-1))),
         ({},poly((1,1),(0,1)),poly((1,1),(0,1),(-1,1))))
    G = tuple(tuple(unit() if i==j else {} for j in range(3)) for i in range(3))
    variable = 1
    fixed = len(shape)-6
    for i, count in enumerate(shape):
        phase = z(1, 4+i-fixed) if i>=fixed else CONST
        arc = matrix_mul(A(phase), T)
        remainder = phase
        for _ in range(count):
            power = z(1, variable)
            arc = matrix_mul(matrix_mul(arc,A(power)),T)
            remainder = add(remainder, power)
            variable += 1
        G = matrix_mul(G,matrix_mul(matrix_mul(arc,A(neg(remainder))),S))
    assert variable == 4
    tr=Counter({CONST:-1})
    for i in range(3):
        tr.update(G[i][i])
    out=[{e:c for e,c in tr.items() if c}]
    s=poly((1,-1),(-1,-1))
    for i in range(3):
        for j in range(i,3):
            left=G[i][j]
            right=bar(G[j][i])
            if i==2:
                left=multiplication(s,left)
            if j==2:
                right=multiplication(right,s)
            out.append(difference(left,right))
    return out


def substitutions(pivots):
    free = [i for i in range(1,DIMENSION) if i not in pivots]
    result = [(Fraction(1),) + (Fraction(0),)*len(free)]
    for i in range(1,DIMENSION):
        if i in pivots:
            row = pivots[i]
            result.append(tuple(Fraction(-row[j],row[i]) for j in (0,*free)))
        else:
            result.append(tuple(Fraction(int(i==j)) for j in (0,*free)))
    return result


def logarithmic_second(equations, residue, substitution):
    denominator = lcm(*(x.denominator for row in substitution for x in row))
    integral = [tuple(int(denominator*x) for x in row) for row in substitution]
    dimension = len(integral[0])
    monomials = list(combinations_with_replacement(range(dimension),2))
    cached = {}
    rows = []
    for polynomial in equations:
        reduced = [Counter() for _ in range(7)]
        for exponent, c in polynomial.items():
            r = (exponent[0]+sum(a*b for a,b in zip(exponent[1:],residue)))%7
            key = cached.get(exponent)
            if key is None:
                key = tuple(sum(a*b for a,b in zip(exponent,column)) for column in zip(*integral))
                cached[exponent] = key
            reduced[r][key] += c
        values = [[0]*len(monomials) for _ in range(7)]
        for vector, contents in zip(values,reduced):
            for linear, c in contents.items():
                if c:
                    for k,(i,j) in enumerate(monomials):
                        vector[k] += c*linear[i]*linear[j]*(1 if i==j else 2)
        rows.extend(row for row in values if any(row))
    return rows, monomials


def basis(rows):
    pivots = {}
    for row in rows:
        row=primitive(row)
        for p, earlier in sorted(pivots.items()):
            if row[p]:
                row=eliminate(row,earlier,p)
        p=next((i for i,c in enumerate(row) if c),None)
        if p is not None:
            pivots[p]=row
    return pivots


def in_span(rows, vector):
    scale=lcm(*(x.denominator for x in map(Fraction,vector)))
    row=[int(scale*x) for x in vector]
    for p, earlier in sorted(rows.items()):
        if row[p]:
            row=eliminate(row,earlier,p)
    return not any(row)


def interior_obstruction(equations, residue, pivots):
    substitution = substitutions(pivots)
    rows, monomials = logarithmic_second(equations,residue,substitution)
    span = basis(rows)
    for i in range(1,4):
        x = substitution[i]
        if in_span(span,[x[j] if k==0 else 0 for k,j in monomials]):
            return f"interior {i}"
    for i,j in combinations_with_replacement(range(1,4),2):
        x,y=substitution[i],substitution[j]
        if in_span(span,[x[k]*y[l]+(x[l]*y[k] if k!=l else 0) for k,l in monomials]):
            return f"product {i},{j}"
    return None
