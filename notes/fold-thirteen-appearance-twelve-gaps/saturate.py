from fractions import Fraction
from itertools import combinations_with_replacement
import re

WIDTH = 12
CONST = WIDTH - 1
MONOMIALS = tuple(combinations_with_replacement(range(WIDTH), 2))
INDEX = {monomial: index for index, monomial in enumerate(MONOMIALS)}
ZERO = Fraction(0)
ONE = Fraction(1)
UNITS = tuple(tuple(ONE if i == j else ZERO for i in range(WIDTH)) for j in range(WIDTH))

def rref(source, width):
    rows = [list(row) for row in source if any(row)]
    pivots = []
    for column in range(width):
        k = len(pivots)
        pivot = next((i for i in range(k, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        scale = rows[k][column]
        rows[k] = [v / scale for v in rows[k]]
        for i, row in enumerate(rows):
            if i != k and row[column]:
                rows[i] = [v - row[column] * r for v, r in zip(row, rows[k])]
        pivots.append(column)
    return rows[:len(pivots)], pivots

def kernel(rows, width):
    reduced, pivots = rref(rows, width)
    for free in range(width):
        if free in pivots:
            continue
        vector = [ZERO] * width
        vector[free] = ONE
        for row, pivot in zip(reduced, pivots):
            vector[pivot] = -row[free]
        yield vector

def product(x, y):
    result = [ZERO] * len(MONOMIALS)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    result[INDEX[tuple(sorted((i,j)))]] += a * b
    return result

def remainder(row, rref_rows, pivots):
    for operation, pivot in zip(rref_rows, pivots):
        if row[pivot]:
            row = [v - row[pivot] * r for v, r in zip(row, operation)]
    return row

def sum_scaled(items,width):
    result = [ZERO] * width
    for coefficient, row in items:
        if coefficient:
            result = [x + coefficient*y for x,y in zip(result,row)]
    return result

def saturation_linear_rows(parameters, quadratics, interiors):
    reduced, pivots = rref(quadratics, len(MONOMIALS))
    for divisor in (UNITS[CONST], *parameters[:interiors]):
        if not any(divisor):
            raise ValueError("A zero divisor should have eliminated the profile")
        columns = [remainder(product(divisor, variable),reduced,pivots) for variable in UNITS]
        yield from kernel(zip(*columns), WIDTH)

def substitute(parameters, quadratics, linear, pivots):
    replacements = list(UNITS)
    for row, pivot in zip(linear, pivots):
        replacements[pivot] = tuple(-x if i != pivot else ZERO for i,x in enumerate(row))
    parameters = [sum_scaled(zip(row,replacements), WIDTH) for row in parameters]
    replaced_monomials = [product(replacements[i],replacements[j]) for i,j in MONOMIALS]
    quadratics = [sum_scaled(zip(row,replaced_monomials),len(MONOMIALS)) for row in quadratics]
    return parameters, quadratics

def palindromic(shape, params):
    offset=0
    inside=[]
    for c in shape:
        count=int(c)
        inside.append(params[offset:offset+count])
        offset+=count
    phases=[[ZERO]*WIDTH,[ZERO]*WIDTH,*params[offset:]]
    arcs=len(shape)
    for anchor,value in enumerate(shape):
        if int(value)%2==0:
            continue
        x,y,z=1,0,0
        for j in range(arcs-1,0,-1):
            x,y=y,x
            if (int(shape[(anchor+j)%arcs])+1)%2:
                y,z=-3*y-4*z,2*y+3*z
        x,y=y,x
        if not (y or z):
            continue
        for difference in range(1,arcs//2+1):
            i,j=(anchor+difference)%arcs,(anchor-difference)%arcs
            if len(inside[i])!=len(inside[j]):
                break
            phase=[p-q+sum(d[k] for d in inside[i]) for k,(p,q) in enumerate(zip(phases[i],phases[j]))]
            if any(phase) or any(any(a+b for a,b in zip(x,y)) for x,y in zip(inside[i],reversed(inside[j]))):
                break
        else:
            return True
    return False

def viable(shape, residues, parameters, quadratics, order):
    interiors=sum(map(int,shape))
    while True:
        if any(not any(p) for p in parameters[:interiors]):
            return 'interior zero', parameters, quadratics
        for residue,p in zip(residues,parameters):
            if not any(p[:-1]) and (p[-1].denominator!=1 or (p[-1]-residue)%order):
                return 'wrong residue', parameters, quadratics
        if palindromic(shape,parameters):
            return 'palindromic', parameters, quadratics
        linear,pivots=rref(saturation_linear_rows(parameters,quadratics,interiors), WIDTH)
        if CONST in pivots:
            return 'affine contradiction', parameters, quadratics
        if not pivots:
            return 'retained', parameters, quadratics
        parameters,quadratics=substitute(parameters,quadratics,linear,pivots)

def records(source):
    pending=None
    for line in source.read_text().splitlines():
        if '->' in line:
            if pending is not None:
                yield pending
            residue, params = line.split('->')
            pending = ([int(c) for c in residue.split()],
                [[Fraction(c) for c in row.split()] for row in re.findall(r'\[([^]]*)\]',params)],[])
        else:
            row=[ZERO]*len(MONOMIALS)
            for i,j,value in re.findall(r'\((\d+),(\d+)\):(-?\d+)',line):
                row[INDEX[int(i),int(j)]]=Fraction(value)
            pending[2].append(row)
    if pending is not None:
        yield pending
