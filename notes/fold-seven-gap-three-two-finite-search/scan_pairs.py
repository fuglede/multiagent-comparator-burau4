"""Factor overlap and complementary norm exactly for a finite phase box."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import islice, product
from math import isqrt

from flint import fmpz_poly

from laurent import add, bar, divide, multiply, norm, scale, shift


one = {0: 1}
s = {-1: -1, 1: -1}
d = add(s, {0: -1})
delta = add(one, scale(multiply(d, d), -1))
d_squared = multiply(d, d)


def exact_quotient(numerator, denominator):
    value, remainder = divide(numerator, denominator)
    if remainder or any(c.denominator != 1 for c in value.values()):
        return None
    return {exp: int(c) for exp, c in value.items()}


def factoring(f):
    low = min(f)
    ordinary = fmpz_poly([f.get(e,0) for e in range(low, max(f)+1)])
    content, factors = ordinary.factor()
    return int(content), [({e: int(c) for e,c in enumerate(factor.coeffs()) if c}, m) for factor,m in factors]


def divisors(factors):
    powers = []
    for f, multiplicity in factors:
        group = [one]
        for _ in range(multiplicity):
            group.append(multiply(group[-1], f))
        powers.append(group)
    for choices in product(*powers):
        f = one
        for choice in choices:
            f = multiply(f, choice)
        yield f


def polynomial_in_x(f):
    """Convert a real reciprocal Laurent polynomial to x=z+1/z."""
    assert f == bar(f)
    trace_last, trace_next = {0: 2}, {1: 1}
    result = {0: f.get(0, 0)}
    for k in range(1, max(f, default=0)+1):
        result = add(result, scale(trace_next, f.get(k, 0)))
        trace_last, trace_next = trace_next, add(shift(trace_next, 1), scale(trace_last, -1))
    return result


def derivative_in_x(f, x):
    return sum(k * c * x**(k-1) for k, c in polynomial_in_x(f).items() if k)


def evaluate(f, x):
    return sum(v*x**k for k,v in f.items())


def norm_factors(E):
    if not E:
        return []
    content, factors = factoring(E)
    square = isqrt(abs(content))
    if square**2 != abs(content):
        return []
    return [scale(f, square) for f in divisors(factors) if norm(scale(f,square)) == E]


def is_seventh_factor(f):
    return len(f) == 7 and max(f)-min(f) == 6 and set(f.values()) in ({1}, {-1})


def screen(pair):
    r, c = pair
    p = add(d_squared, scale(shift(multiply(d,delta),r),-1))
    q = shift(delta,c)
    w = add(bar(q), scale(p,-1))
    content, factors = factoring(w)
    assert abs(content) == 1 and evaluate(w,-1) == -1
    stats = Counter(pairs=1)
    survivors = []
    pq = multiply(p,q)
    for a in divisors(factors):
        b = bar(exact_quotient(w,a))
        if len(a)==1 or len(b)==1:
            continue
        if is_seventh_factor(a) or is_seventh_factor(b):
            # A seventh-factor coordinate is excluded by its unit-circle pole.
            stats["pure seventh"]+=1
            continue
        stats["both nonunit"]+=1
        Na, Nb = norm(a),norm(b)
        third_a, third_b = (derivative_in_x(F,-1) for F in (Na,Nb))
        if third_a*third_b:
            stats["third-root"]+=1
            continue
        if r%2:
            A, B = (derivative_in_x(F,-2) for F in (Na,Nb))
            twice = 2*r*r+A*B
            if twice<0 or twice%2 or isqrt(twice//2)**2 != twice//2:
                stats["minus-one"]+=1
                continue
        if not r%4 and derivative_in_x(Na,0)*derivative_in_x(Nb,0):
            stats["fourth-root"]+=1
            continue
        numerator = add({0:2},scale(add(Na,Nb,pq,bar(pq)),-1))
        E = exact_quotient(numerator,s)
        if not E:
            stats["not a norm"]+=1
            continue
        nf = norm_factors(E)
        if not nf:
            stats["not a norm"]+=1
            continue
        stats["axis candidates"]+=1
        survivors.append((r,c,a,b,nf))
    degrees = sorted(max(f) for f, multiplicity in factors for _ in range(multiplicity))
    return stats, survivors, degrees


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--r-start", type=int, default=0)
    parser.add_argument("--r-stop", type=int)
    parser.add_argument("--solve", action="store_true", help="recover arcs for any remaining axes")
    args = parser.parse_args()
    stop = args.bound+1 if args.r_stop is None else args.r_stop
    if not (0 <= args.r_start <= stop <= args.bound+1):
        parser.error("the r interval must lie inside the nonnegative phase box")
    pairs = ((r, c) for r in range(args.r_start, stop)
             for c in range(-args.bound, args.bound+1) if r > 0 or c >= 0)
    stats = Counter()
    with ProcessPoolExecutor(args.jobs) as pool:
        while batch := list(islice(pairs, 256)):
            for (r,c), (results,survivors,degrees) in zip(batch, pool.map(screen, batch, chunksize=16)):
                stats.update(results)
                if results["both nonunit"] and c != -r:
                    print("other split", r, c, degrees, dict(results), flush=True)
                for candidate in survivors:
                    print("survivor", candidate, flush=True)
                if survivors and args.solve:
                    from solve_pair import matrix_axes, recover

                    for G in matrix_axes(r, c, include_units=False):
                        for witness in recover(r, c, G, 2):
                            print("recovered identity square", (r,c), witness, flush=True)
                            return
                    stats["no recovered arcs"] += 1
                if c == args.bound:
                    print("through", r, "counts", dict(stats), flush=True)
    print("total", dict(stats), flush=True)


if __name__=="__main__":
    main()
