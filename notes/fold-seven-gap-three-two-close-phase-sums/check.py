"""Replay the unbounded seven-gap phase-sum strip from k=8 through k=134."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from runpy import run_path
from subprocess import run

from flint import nmod_poly
from sympy import primerange


source = Path(__file__).resolve().parents[1] / 'fold-seven-gap-three-two-short-separation' / 'check.py'
previous = run_path(str(source))
coeffs, weight, fmpz_poly = (previous[name] for name in ('coeffs', 'weight', 'fmpz_poly'))
inspect_partitions = previous['inspect_partitions']
C, D, E = previous['blocks']
from scan_pairs import add, d, delta, factoring, multiply, norm, scale, screen, shift


SUMS = range(8, 135)
MODULI = tuple(primerange(3, 350))


def reverse(polynomial):
    return fmpz_poly(list(reversed(coeffs(polynomial))))


def blocks(k, direction):
    positive = fmpz_poly([0]*(k-1)+[1])*E+D
    if direction == 1:
        return reverse(positive), C
    return -positive, -C


def group(U, V, M, success):
    allowed, rejected = inspect_partitions(U, V, M)
    assert max(rejected.values()) <= 48
    tests = {pair: size-1 for pair, size in rejected.items()}
    tests.update(dict.fromkeys(allowed, success))
    yield [U.degree()+V.degree(), len(tests)]
    for (a,b), zeros in tests.items():
        yield [zeros, len(a), *a, len(b), *b]


def prefix_input():
    short = list(group(-D, -C, -E, 6))
    for k in SUMS:
        for direction in ((1,-1) if k<36 else (-1,)):
            U,V = blocks(k,direction)
            assert U[0] == 1 and V[0] == -direction
            limit = weight(U)+weight(V)
            assert limit == 20
            target = coeffs(U*V)
            extra = k>=55 and direction<0
            yield [k, direction, 3*k+100, limit, len(target), 2 if extra else 1]
            yield target
            yield from group(U, V, fmpz_poly([]), 0)
            if extra:
                yield from short


def verify_prefixes(program, inputs, expected):
    data = '\n'.join(' '.join(map(str,row)) for row in inputs)+'\n'
    checked = run([str(program.resolve())], input=data, encoding='ascii', capture_output=True, check=True)
    cuts = {}
    peaks = []
    for line in checked.stdout.splitlines():
        k,direction,length,remaining,peak = map(int,line.split())
        assert not remaining, (k,direction,length,remaining)
        assert (k,direction) not in cuts
        cuts[k,direction] = length
        peaks.append(peak)
    assert set(cuts) == expected
    print(f'Exhausted {len(cuts)} tail prefix searches. Largest state list {max(peaks)}.', flush=True)
    return cuts


def forbidden_power(factor, target_ratio):
    coefficients = [factor.get(j,0) for j in range(max(factor)+1)]
    for prime in MODULI:
        for root,_ in nmod_poly(coefficients,prime).roots():
            a = int(root)
            if a == 0:
                continue
            d_value = (-1-a-pow(a,-1,prime)) % prime
            numerator, denominator = target_ratio(a, d_value, prime)
            denominator %= prime
            if not denominator:
                continue
            target = numerator*pow(denominator,-1,prime) % prime
            power = 1
            while power != target:
                power = power*a % prime
                if power == 1:
                    return True
    return False


def verify_reciprocals():
    counts = Counter()
    d_squared = multiply(d,d)
    for k in SUMS:
        scale_term = norm(add({0:1},shift(d,k)))
        H = add(multiply(d_squared,d_squared),
                scale(multiply(multiply(delta,delta),scale_term),-1))
        content, factors = factoring(H)
        assert abs(content) == 1 and abs(H[min(H)]) == abs(H[max(H)]) == 1
        for factor,multiplicity in factors:
            if factor == dict.fromkeys(range(7),1):
                assert k%7 == 0 and multiplicity == 1
                counts['seventh'] += 1
            else:
                def target_ratio(a, d_value, prime):
                    return d_value**2, (1-d_value**2)*(d_value+pow(a,-k,prime))

                assert forbidden_power(factor, target_ratio), (k,factor)
                counts['modular'] += 1
    print(f'Reciprocal factors {dict(counts)}.', flush=True)


def finite_pairs(cuts):
    for k in SUMS:
        m = cuts[k,-1]
        lower_tail = min(k+7-2*m,-m-1,-55)
        if k >= 36:
            upper_tail = k+35
        else:
            m = cuts[k,1]
            upper_tail = max(2*m-8,k+m,k+54)
        yield from ((r,k-r) for r in range(lower_tail+1,upper_tail))


def verify_finite(pairs,jobs):
    counts = Counter()
    with ProcessPoolExecutor(max_workers=jobs) as workers:
        for row,survivors,_ in workers.map(screen,pairs,chunksize=32):
            assert not survivors, survivors
            counts.update(row)
    print(f'Finite intervals {dict(counts)}.', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('prefix_binary', type=Path)
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    expected = {(k,direction) for k in SUMS
                for direction in ((1,-1) if k<36 else (-1,))}
    cuts = verify_prefixes(args.prefix_binary, prefix_input(), expected)
    verify_reciprocals()
    verify_finite(finite_pairs(cuts),args.jobs)


if __name__ == '__main__':
    main()
