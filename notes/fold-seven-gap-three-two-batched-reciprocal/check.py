"""Check three/two reciprocal overlap factors using exact modular gcds."""

from argparse import ArgumentParser
from collections import defaultdict
from math import isqrt
from time import monotonic

from flint import fmpz_poly, nmod_poly


def trace_polynomials(bound, prime):
    d = nmod_poly([0, 1], prime)
    delta = 1 - d * d
    seventh = d**3 + 2 * d * d - d - 1
    t = -1 - d
    p_constant = -d**4 + delta**3
    q_constant = -d**4 - delta**3
    p_multiplier = d**3 * delta
    q_multiplier = d * d * delta
    previous, trace = nmod_poly([0], prime), nmod_poly([2], prime)
    for n in range(bound + 1):
        p = p_multiplier * trace + p_constant
        q = q_multiplier * trace + q_constant
        if n % 7 == 0:
            p, p_remainder = divmod(p, seventh)
            q, q_remainder = divmod(q, seventh)
            assert not p_remainder and not q_remainder
        assert p and q
        yield n, p, q
        previous, trace = trace, t * trace - previous if n else t


def product_level(polynomials):
    """Pair adjacent factors and carry an unpaired final factor forward."""
    products = [
        polynomials[i] * polynomials[i + 1]
        for i in range(0, len(polynomials) - 1, 2)
    ]
    if len(polynomials) % 2:
        products.append(polynomials[-1])
    return products


def balanced_product(polynomials):
    while len(polynomials) > 1:
        polynomials = product_level(polynomials)
    return polynomials[0]


def remainders(polynomials, dividend):
    """Compute a common dividend's remainder at each leaf of a product tree."""
    levels = [polynomials]
    while len(levels[-1]) > 1:
        levels.append(product_level(levels[-1]))
    residues = [dividend % levels[-1][0]]
    for level in reversed(levels[:-1]):
        residues = [residues[i // 2] % modulus for i, modulus in enumerate(level)]
    return residues


def pass_prime(rows, bound, prime):
    columns = 0
    for row in rows:
        columns |= row
    r_indices, p_polynomials = [], []
    c_indices, q_polynomials = [], []
    for n, p, q in trace_polynomials(bound, prime):
        if rows[n]:
            r_indices.append(n)
            p_polynomials.append(p)
        if columns & (1 << n):
            c_indices.append(n)
            q_polynomials.append(q)

    aggregate = balanced_product(q_polynomials)
    residues = remainders(p_polynomials, aggregate)
    factors_by_key = {}
    row_keys = {}
    for r, p, residue in zip(r_indices, p_polynomials, residues):
        common = p.gcd(residue)
        if common.degree() <= 0:
            rows[r] = 0
            continue
        row_keys[r] = []
        for factor, _ in common.factor()[1]:
            key = bytes(map(int, factor.coeffs()))
            factors_by_key.setdefault(key, factor)
            row_keys[r].append(key)
    if not factors_by_key:
        return 0, 0

    support = balanced_product(list(factors_by_key.values()))
    if support.degree() > 3 * bound:
        residues = remainders(q_polynomials, support)
    else:
        residues = [support % q for q in q_polynomials]
    columns_by_factor = defaultdict(int)
    for c, q, residue in zip(c_indices, q_polynomials, residues):
        common = q.gcd(residue)
        if common.degree() > 0:
            for factor, _ in common.factor()[1]:
                key = bytes(map(int, factor.coeffs()))
                columns_by_factor[key] |= 1 << c

    for r, keys in row_keys.items():
        supported_columns = 0
        for key in keys:
            supported_columns |= columns_by_factor[key]
        rows[r] &= supported_columns
    return len(row_keys), len(factors_by_key)


def overlap(r, c):
    p_block = [1, 3, 5, 6, 5, 3, 1]
    q_block = [-1, -2, -2, -2, -1]
    constant = [-1, -2, -3, -2, -1]
    coefficients = defaultdict(int)
    for start, block in ((r - 3, p_block), (-c - 2, q_block), (-2, constant)):
        for exponent, coefficient in enumerate(block, start):
            coefficients[exponent] += coefficient
    terms = {exponent: a for exponent, a in coefficients.items() if a}
    return fmpz_poly([terms.get(k, 0) for k in range(min(terms), max(terms) + 1)])


def verify_residual(rows):
    count = 0
    unexpected = []
    seventh = fmpz_poly([1] * 7)
    one = fmpz_poly([1])
    for r, candidates in enumerate(rows):
        while candidates:
            bit = candidates & -candidates
            abs_c = bit.bit_length() - 1
            candidates ^= bit
            count += 1
            for c in ((abs_c, -abs_c) if abs_c else (0,)):
                w = overlap(r, c)
                reverse = fmpz_poly(list(reversed(w.coeffs())))
                found = w.gcd(reverse)
                expected = seventh if r % 7 == c % 7 == 0 else one
                if found != expected:
                    unexpected.append((r, c, found))
    return count, unexpected


def small_prime(value):
    prime = int(value)
    if not 2 <= prime < 256 or any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
        raise ValueError("expected a prime between 2 and 251")
    return prime


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument(
        "--primes", type=small_prime, nargs="+", default=[2, 3, 5, 7, 11, 13, 17, 19, 23]
    )
    args = parser.parse_args()
    if args.bound < 2:
        parser.error("bound must be at least 2")

    all_columns = (1 << (args.bound + 1)) - 1
    rows = [0, 0] + [all_columns] * (args.bound - 1)
    for prime in args.primes:
        start = monotonic()
        row_gcds, factors = pass_prime(rows, args.bound, prime)
        remaining = sum(row.bit_count() for row in rows)
        print(
            f"p={prime} nontrivial_row_gcds={row_gcds} unique_factors={factors} "
            f"remaining={remaining} elapsed={monotonic() - start:.2f}s",
            flush=True,
        )
        if not remaining:
            break
    count, unexpected = verify_residual(rows)
    small_rows, small_unexpected = verify_residual([all_columns, all_columns])
    unexpected.extend(small_unexpected)
    print(
        f"exact integer gcd fallbacks={count}; low-phase pairs={small_rows}; "
        f"unexpected gcds={len(unexpected)}"
    )
    for item in unexpected:
        print(item)
    if unexpected:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
