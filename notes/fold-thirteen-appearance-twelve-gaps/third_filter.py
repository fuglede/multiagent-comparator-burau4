from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm

from saturate import rref, kernel, palindromic, WIDTH, CONST, UNITS

VARIABLES=WIDTH-1
M0=(0,)*VARIABLES
UNIT={M0:Q(1)}
AXES=[{tuple(int(i==j) for i in range(VARIABLES)):Q(1)} for j in range(VARIABLES)]
AXES.append(UNIT)

def add_scaled(left,right,factor):
    result=dict(left)
    for m,c in right.items():
        result[m]=result.get(m,0)+factor*c
        if not result[m]: del result[m]
    return result

def mul(left,right):
    result={}
    for a,c in left.items():
        for b,d in right.items():
            term=tuple(x+y for x,y in zip(a,b))
            result[term]=result.get(term,0)+c*d
    return {m:c for m,c in result.items() if c}

def linear(vector):
    return {next(iter(unit)):q for q,unit in zip(vector,AXES) if q}

class Space:
    def __init__(self):
        self.basis={}

    def reduce(self,p):
        for m in sorted(self.basis,reverse=True):
            if p.get(m):
                p=add_scaled(p,self.basis[m],-p[m])
        return p

    def insert(self,p):
        p=self.reduce(p)
        if p:
            pivot=max(p)
            scale=p[pivot]
            self.basis[pivot]={m:c/scale for m,c in p.items()}

def output_jets(file, order):
    equations=None
    for raw in file.read_text().splitlines():
        if raw.startswith("profile "):
            if equations is not None: yield equations
            equations=[[{} for _ in range(9*order)] for _ in range(4)]
        else:
            a,b=raw.split(':')
            degree,*monomial=map(int,a.split())
            for i,c in enumerate(map(int,b.split())):
                if c: equations[degree][i][tuple(monomial)]=Q(c)
    if equations is not None: yield equations

def constraints_modulo(residues,parameters,q):
    for i,p in enumerate(parameters):
        value=sum(a*b for a,b in zip(p,[*residues,1]))-residues[i]
        if (value*lcm(*(c.denominator for c in p))).numerator%q:
            return False
    return True

def replace_poly(poly, substitution):
    result={}
    for monomial,c in poly.items():
        terms=UNIT
        for i,d in enumerate(monomial):
            for _ in range(d):
                terms=mul(terms,substitution[i])
        result=add_scaled(result,terms,c)
    return result

def saturated(shape,residues,parameters,conditions,max_degree,order):
    interior_count=sum(map(int,shape))
    while True:
        if not constraints_modulo(residues,parameters,order):
            return "wrong residue",parameters,conditions
        if any(not any(p) for p in parameters[:interior_count]):
            return "interior zero",parameters,conditions
        if palindromic(shape,parameters):
            return "inverse paired",parameters,conditions
        active=[i for i in range(VARIABLES) if any(p[i] for p in parameters)]
        space=Space()
        for p in conditions:
            if not p: continue
            budget=max_degree-max(sum(m) for m in p)
            for k in range(budget+1):
                for variables in combinations_with_replacement(active,k):
                    factor=UNIT
                    for v in variables: factor=mul(factor,AXES[v])
                    space.insert(mul(p,factor))
        interiors=[linear(p) for p in parameters[:interior_count]]
        if len(interiors)==max_degree:
            # The nine-gap replay checks the product of all three interiors.
            products=[tuple(interiors)]
        else:
            products=(items for degree in range(max_degree+1)
                      for items in combinations_with_replacement(interiors,degree))
        for factors in products:
            product=UNIT
            for interior in factors:
                product=mul(product,interior)
            if not space.reduce(product):
                return f"vanishing product {len(factors)}",parameters,conditions
        relations=[]
        for count in range(max_degree):
            for parts in combinations_with_replacement(interiors,count):
                divisor=UNIT
                for p in parts: divisor=mul(divisor,p)
                columns=[space.reduce(mul(divisor,b)) for b in AXES]
                monomials=sorted({m for column in columns for m in column})
                rows=[[column.get(m,Q(0)) for column in columns] for m in monomials]
                relations.extend(kernel(rows,WIDTH))
        rows,pivots=rref(relations,WIDTH)
        if CONST in pivots:
            return "affine contradiction",parameters,conditions
        if not pivots:
            return f"retained rank {len(space.basis)}",parameters,conditions
        vectors=list(UNITS)
        for row,pivot in zip(rows,pivots):
            vectors[pivot]=tuple(-v if i!=pivot else Q(0) for i,v in enumerate(row))
        params_after=[]
        for p in parameters:
            params_after.append([sum(p[k]*vectors[k][j] for k in range(WIDTH)) for j in range(WIDTH)])
        parameters=params_after
        conditions=[replace_poly(p,list(map(linear,vectors))) for p in conditions]
