"""Check exact cyclotomic logarithmic jets for the nine-appearance case."""

from collections import Counter
from fractions import Fraction
from itertools import product


DIMENSION = 8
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


def equations():
    S = (({},unit(),{}),(unit(),{},{}),({},{},unit()))
    T = ((unit(),{},{}),({},poly((1,-1),(0,-1),(-1,-1)),
                                  poly((1,-1),(0,-1),(-1,-1),(-2,-1))),
         ({},poly((1,1),(0,1)),poly((1,1),(0,1),(-1,1))))
    m = z(1,1)
    G = matrix_mul(matrix_mul(matrix_mul(matrix_mul(T,A(m)),T),A(neg(m))),S)
    G = matrix_mul(G,matrix_mul(T,S))
    for i in range(2,8):
        phase=z(1,i)
        turn=matrix_mul(matrix_mul(matrix_mul(A(phase),T),A(neg(phase))),S)
        G=matrix_mul(G,turn)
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


def residue(exp, phases):
    # The interior exponent's residue is zero, but its derivative
    # coefficient is retained in evaluate.
    return (exp[0] + sum(x*y for x, y in zip(exp[2:], phases))) % 11


def evaluate(entry, phases):
    summary=[0]*11
    lins=[[0]*8 for _ in range(11)]
    for exp, c in entry.items():
        r=residue(exp,phases)
        summary[r]+=c
        for i,a in enumerate(exp):
            lins[r][i]+=c*a
    # Reducing modulo the eleventh cyclotomic polynomial replaces
    # the coefficient at z^10 by its negative in the others.
    if any(value != summary[-1] for value in summary[:-1]):
        raise ValueError(f"Nonzero base specialization at {phases}")
    return [[a-b for a, b in zip(row, lins[-1])] for row in lins[:-1]]


def force_interior_zero(rows):
    rref={}
    for vals in rows:
        if not any(vals):
            continue
        v=list(map(Fraction,vals))
        for p in sorted(rref):
            c=v[p]
            if c:
                v=[x-c*y for x,y in zip(v,rref[p])]
        p=next((i for i in range(1,8) if v[i]),0)
        if not p:
            if v[0]:
                return True  # An inconsistent system has no bad solution.
            continue
        v=[x/v[p] for x in v]
        for j,u in rref.items():
            if u[p]:
                rref[j]=[x-u[p]*y for x,y in zip(u,v)]
        rref[p]=v
    return rref.get(1) == [0, 1, 0, 0, 0, 0, 0, 0]


def main():
    polynomials = equations()
    checked = 0
    for a2, a3, a4 in product(range(11), repeat=3):
        phases = a2, a3, a4, a3, a2, 0
        jets = (equation for polynomial in polynomials for equation in evaluate(polynomial, phases))
        if not force_interior_zero(jets):
            raise SystemExit(f"Interior exponent not forced to zero at {phases}")
        checked += 1
    print(f"All {checked} exact logarithmic jets force the interior exponent to be zero.")


if __name__ == "__main__":
    main()
