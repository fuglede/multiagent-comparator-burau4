"""Replay the end-difference strip from r=8 through r=134."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from runpy import run_path


source = Path(__file__).resolve().parents[1] / 'fold-seven-gap-three-two-close-phase-sums' / 'check.py'
previous = run_path(str(source))
C, D, E = (previous[name] for name in ('C', 'D', 'E'))
coeffs, weight, fmpz_poly, reverse, group = (
    previous[name] for name in ('coeffs', 'weight', 'fmpz_poly', 'reverse', 'group')
)
verify_prefixes, forbidden_power, verify_finite = (
    previous[name] for name in ('verify_prefixes', 'forbidden_power', 'verify_finite')
)
from scan_pairs import add, d, delta, factoring, multiply, norm, scale, shift


DIFFERENCES = range(8, 135)


def directions(r):
    return (1,-1) if r<54 else (-1,)


def prefix_input():
    short = list(group(-D, -C, -E, 6))
    for r in DIFFERENCES:
        P = fmpz_poly([0]*(r-1)+[1])*E+C
        for direction in directions(r):
            U,V = (reverse(P),D) if direction>0 else (-D,-P)
            assert U[0] == 1 and V[0] == -direction
            limit = weight(U)+weight(V)
            assert limit == 20
            target = coeffs(U*V)
            extra = r>=55 and direction<0
            yield [r, direction, 3*r+100, limit, len(target), 2 if extra else 1]
            yield target
            yield from group(U, V, fmpz_poly([]), 0)
            if extra:
                yield from short


def verify_reciprocals():
    counts = Counter()
    for r in DIFFERENCES:
        p = add(multiply(d,d),scale(shift(multiply(d,delta),r),-1))
        H = add(norm(p),scale(norm(delta),-1))
        content, factors = factoring(H)
        assert abs(content) == 1 and abs(H[min(H)]) == abs(H[max(H)]) == 1
        for factor,multiplicity in factors:
            if factor == dict.fromkeys(range(7),1):
                assert r%7 == 0 and multiplicity == 1
                counts['seventh'] += 1
            else:
                def target_ratio(a, d_value, prime):
                    denominator = 1-d_value**2
                    numerator = d_value**2-d_value*denominator*pow(a,r,prime)
                    return numerator, denominator

                assert forbidden_power(factor,target_ratio), (r,factor)
                counts['modular'] += 1
    assert counts == {'modular':127,'seventh':18}
    print(f'Reciprocal factors {dict(counts)}.', flush=True)


def finite_pairs(cuts):
    for r in DIFFERENCES:
        m = cuts[r,-1]
        lower = min(7-2*m,-r-m-1,-r-55)
        if r>=54:
            upper = 53
        else:
            m = cuts[r,1]
            upper = max(2*m-r-8,m,54)
        yield from ((r,c) for c in range(lower+1,upper))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('prefix_binary',type=Path)
    parser.add_argument('--jobs',type=int,default=3)
    args = parser.parse_args()
    expected = {(r,direction) for r in DIFFERENCES for direction in directions(r)}
    cuts = verify_prefixes(args.prefix_binary,prefix_input(),expected)
    verify_reciprocals()
    verify_finite(finite_pairs(cuts),args.jobs)


if __name__ == '__main__':
    main()
