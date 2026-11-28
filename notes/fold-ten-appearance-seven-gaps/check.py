"""Replay the exact exclusions with three interior powers and six exterior phases."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from higher import basis, equations, in_span, interior_obstruction
from linear import classify

ROOT = Path(__file__).resolve().parent


def shapes(turns):
    representatives = set()
    for indices in combinations_with_replacement(range(turns),3):
        shape = tuple(indices.count(i) for i in range(turns))
        representatives.add(max(shape[i:]+shape[:i] for i in range(turns)))
    assert len(representatives)==(12 if turns==7 else 15)
    return sorted(representatives,reverse=True)


def palindromic(pivots, turns):
    rows = basis(pivots.values())
    fixed = turns-6
    def axis(phase):
        return 4+phase-fixed if phase>=fixed else None

    for left in range(1,(turns+1)//2):
        a,b=axis(left),axis(turns-left)
        target=[int(i==a)-int(i==b) for i in range(10)]
        if not in_span(rows,target):
            return False
    return True


def validate_retained(shape, retained):
    findings = Counter()
    polynomials = None
    for line in retained.open():
        item=json.loads(line)
        pivots={int(i):row for i,row in item["pivots"].items()}
        if shape[0]==3 and palindromic(pivots,len(shape)):
            findings["palindromic tails"]+=1
            continue
        if polynomials is None:
            polynomials=equations(shape)
        certificate=interior_obstruction(polynomials,item["residues"],pivots)
        if certificate is None:
            raise RuntimeError(f"{shape}: no exclusion at {item['residues']}")
        findings[certificate]+=1
    return findings


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--cxx",default="c++")
    parser.add_argument("--even",action="store_true",
                        help="check eight odd gaps at eleven appearances")
    args=parser.parse_args()
    turns=8 if args.even else 7
    first_counts = Counter()
    final_counts = Counter()
    with TemporaryDirectory(prefix="burau-ten-seven-gap-") as temp:
        scratch=Path(temp)
        for name in ("screen","first"):
            run([args.cxx,"-std=c++17","-O3","-Wall","-Wextra","-Wpedantic",
                 str(ROOT/(name+".cpp")),"-o",str(scratch/name)],check=True)
        for shape in shapes(turns):
            spelling="".join(map(str,shape))
            raw,jet,retained=(scratch/label for label in ("residues","jets","retained"))
            with raw.open("w") as out:
                run([scratch/"screen",spelling],stdout=out,check=True)
            with raw.open() as inputs, jet.open("w") as out:
                run([scratch/"first",spelling],stdin=inputs,stdout=out,check=True)
            counts=classify(jet,retained)
            assert sum(counts.values())==len(raw.read_text().splitlines())
            findings=validate_retained(shape,retained)
            assert sum(findings.values())==counts["retained"]
            first_counts.update(counts)
            final_counts.update(findings)
            print(spelling,dict(counts),dict(findings),flush=True)
    expected = (99147, 422, 342) if args.even else (71208, 419, 349)
    actual = (sum(first_counts.values()), sum(final_counts.values()),
              final_counts["palindromic tails"])
    assert actual == expected


if __name__=="__main__":
    main()
