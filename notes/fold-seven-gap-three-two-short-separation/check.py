"""Exhaust coefficient prefixes for three separated overlap blocks."""

from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path


source = Path(__file__).resolve().parents[1] / 'fold-seven-gap-three-two-separated-blocks' / 'check.py'
previous = run_path(str(source))
coeffs, sparse, weight, normalized, failure_size = (
    previous[name] for name in ('coeffs', 'sparse', 'weight', 'normalized', 'failure_size')
)
add, norm, scale, fmpz_poly = (previous[name] for name in ('add', 'norm', 'scale', 'fmpz_poly'))
blocks = tuple(previous[name] for name in ('C', 'D', 'E'))
MIDDLE_LAGS = (9, 8, 6)


def inspect_partitions(U, V, M):
    """Classify the exact outer products that fit the coefficient budget."""
    content, factors = (U*V).factor()
    powers = [[factor**i for i in range(multiplicity+1)]
              for factor, multiplicity in factors]
    desired_norm = add(norm(sparse(U)), norm(sparse(V)), norm(sparse(M)))
    allowed = {normalized(U, V), normalized(V, U)}
    rejected = {}
    for selection in product(*(range(len(group)) for group in powers)):
        a, b = fmpz_poly([1]), fmpz_poly([content])
        for index, group in zip(selection, powers):
            a *= group[index]
            b *= group[-index-1]
        if weight(a)+weight(b) > 20:
            continue
        pair = normalized(a, b)
        if pair in allowed:
            continue
        h = add(desired_norm, scale(norm(sparse(a)), -1), scale(norm(sparse(b)), -1))
        size = failure_size(h)
        assert size is not None
        rejected[pair] = size
    return allowed, rejected


def exhaust_prefixes(outer, separation):
    left, right = outer
    middle = 3-left-right
    U, V, M = (blocks[index] for index in (left, right, middle))
    allowed, rejected = inspect_partitions(U, V, M)
    target = coeffs(U*V)
    sign = target[0]
    required_lag = MIDDLE_LAGS[middle]
    assert sign in (-1, 1)
    assert separation > max(required_lag, max(rejected.values())-1)
    # The tuple also tracks current energy and the two trimmed lengths.
    remaining = [((1,), (sign,), 2, 1, 1)]
    established = set()
    for index in range(1, separation):
        extensions = []
        desired = target[index] if index < len(target) else 0
        for a, b, used, len_a, len_b in remaining:
            cross = sum(a[i]*b[index-i] for i in range(max(1, index+1-len_b), min(index, len_a)))
            bound = isqrt(20-used)
            for x in range(-bound, bound+1):
                y = desired-cross-sign*x
                cost = used+x*x+y*y
                if cost > 20:
                    continue
                next_a, next_b = a+(x,), b+(y,)
                next_len_a = index+1 if x else len_a
                next_len_b = index+1 if y else len_b
                quiet = index+1-max(next_len_a, next_len_b)
                trimmed = (next_a[:next_len_a], next_b[:next_len_b])
                failure = rejected.get(trimmed)
                if failure is not None and quiet >= failure-1:
                    continue
                if quiet >= required_lag and trimmed in allowed:
                    established.add(trimmed)
                    continue
                extensions.append((next_a, next_b, cost, next_len_a, next_len_b))
        remaining = extensions
        if not remaining:
            assert established == allowed
            return index+1
    raise AssertionError(f'unresolved prefixes for {outer}: {len(remaining)}')


def main():
    cutoffs = {(0, 1): 128, (0, 2): 29, (1, 2): 47}
    for outer, bound in cutoffs.items():
        cutoff = exhaust_prefixes(outer, bound)
        print(f'Outer blocks {outer}: all prefixes resolved at length {cutoff}.', flush=True)


if __name__ == '__main__':
    main()
