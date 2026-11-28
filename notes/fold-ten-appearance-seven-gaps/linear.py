"""Classify exact affine first jets and retain the rational solution spaces."""

from collections import Counter
from fractions import Fraction
import json
from math import gcd
from pathlib import Path
from sys import argv


def primitive(row):
    divisor = gcd(*row)
    return [coefficient // divisor for coefficient in row] if divisor else row


def eliminate(left, right, index):
    a, b = left[index], right[index]
    divisor = gcd(a,b)
    return primitive([(b//divisor)*x-(a//divisor)*y for x,y in zip(left,right)])


def row_reduce(rows, variables):
    pivots = {}
    for equation in rows:
        row = primitive(equation)
        for index, pivot in sorted(pivots.items()):
            if row[index]:
                row = eliminate(row,pivot,index)
        index = next((i for i in range(1,variables+1) if row[i]),0)
        if not index:
            if row[0]:
                return None
            continue
        for other, pivot in pivots.items():
            if pivot[index]:
                pivots[other] = eliminate(pivot,row,index)
        pivots[index] = row
    return pivots


def fixed_interior(pivots, residues):
    for i, r in enumerate(residues[:3],1):
        row = pivots.get(i)
        if row is not None and all(not value for j,value in enumerate(row[1:],1) if j!=i):
            value = Fraction(-row[0], row[i])
            if not value:
                return "interior-zero"
            if value.denominator!=1 or int(value)%7 != r:
                return "fixed-incompatible"
    return None


def profiles(stream):
    header = None
    rows = []
    for line in stream:
        record = line.split()
        if record[0]=="profile":
            if header is not None:
                yield header, rows
            header = list(map(int,record[1:]))
            rows = []
        else:
            if header is None:
                raise ValueError("missing profile header")
            rows.append(list(map(int,record)))
    if header is not None:
        yield header, rows


def classify(src, out):
    counts = Counter()
    seen = set()
    with src.open() as stream, out.open("w") as retained:
        for header, rows in profiles(stream):
            *residues, valid = header
            if len(residues)!=9 or any(not 0<=r<7 for r in residues):
                raise ValueError("invalid profile")
            key=tuple(residues)
            if key in seen:
                raise ValueError("duplicate profile")
            seen.add(key)
            if not valid:
                counts["base-nonzero"] += 1
                continue
            pivots = row_reduce(rows,len(residues))
            if pivots is None:
                counts["inconsistent"] += 1
                continue
            fixed = fixed_interior(pivots, residues)
            if fixed is not None:
                counts[fixed] += 1
                continue
            if any((row[0]+sum(a*b for a,b in zip(row[1:],residues)))%7
                   for row in pivots.values()):
                counts["residue-incompatible"] += 1
                continue
            counts["retained"] += 1
            retained.write(json.dumps({"residues":residues, "pivots":pivots})+"\n")
    return counts


if __name__=="__main__":
    print(classify(*map(Path,argv[1:])))
