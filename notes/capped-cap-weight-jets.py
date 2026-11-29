"""Apply the five cap conditions and exact sixth-order tests to circulation bases."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from math import factorial
from pathlib import Path
from runpy import run_path

from sympy import Matrix, QQ, expand, groebner, symbols
from sympy.polys.rings import ring

notes = Path(__file__).resolve().parent
jets = run_path(str(notes / 'capped-boundary-deletion-jets.py'))
weights = run_path(str(notes / 'capped-cap-weights.py'))
certificate, scale, reciprocal = (jets[name] for name in ('certificate', 'scale', 'reciprocal'))
decode = {'-': -1, '.': 0, '+': 1}


@cache
def slope_product(cap, word):
    value = Matrix.eye(3)
    slopes = weights['slopes'](cap)
    for letter in word:
        value *= slopes[letter]
    return tuple(value)


def mixed_coefficients(colors, exponents, variables, degree):
    """Multiply the truncated noncommutative exponential series in QQ[variables]."""
    coefficient_ring, *_ = ring(variables, QQ)
    value = {(): coefficient_ring.one}
    for color, expression in zip(colors, exponents):
        exponent = coefficient_ring.from_expr(expression)
        powers = [exponent**k / factorial(k) for k in range(1, degree + 1)]
        updated = value.copy()
        for word, coefficient in value.items():
            for k, power in enumerate(powers[:degree-len(word)], 1):
                term = word + (color,)*k
                updated[term] = updated.get(term, coefficient_ring.zero) + coefficient*power
        value = {word: coefficient for word, coefficient in updated.items() if coefficient}
    return {word: coefficient.as_expr() for word, coefficient in value.items()
            if len(word) == degree and len(set(word)) == 3}


def test(colors, basis):
    variables = symbols(f'e:{len(basis)}')
    exponents = tuple(sum(c*v for c, v in zip(row, variables)) for row in zip(*basis))
    equations = ()
    for degree, label in ((3, 'cubic'), (4, 'quartic')):
        mixed = mixed_coefficients(colors, exponents, variables, degree)
        reduced = jets['reduce_constraints']((*equations, *mixed.values()), exponents, variables)
        if reduced is None:
            return label
        equations, exponents, variables = reduced

    first = exponents[0]
    pivot = next(v for v in variables if first.diff(v) != 0)
    replacement = (1 - first.subs(pivot, 0)) / first.diff(pivot)
    variables = tuple(v for v in variables if v != pivot)
    equations = [expand(p.subs(pivot, replacement)) for p in equations]
    exponents = [expand(p.subs(pivot, replacement)) for p in exponents]
    denominator = 1
    for exponent in dict.fromkeys(exponents):
        denominator *= exponent
    quartic = groebner([*equations, certificate*denominator - 1], certificate, *variables,
                      order='grevlex', domain=QQ)
    if list(quartic) == [1]:
        return 'saturated quartic'

    fifth = mixed_coefficients(colors, exponents, variables, 5)
    equations = tuple(jets['peripheral_coefficients'](fifth).values())
    for cap in range(5):
        equations += jets['matrix_coefficients'](fifth, lambda word: slope_product(cap, word))
    residues = [residue for equation in dict.fromkeys(equations)
                if (residue := quartic.reduce(expand(equation))[1])]
    quintic = groebner([*quartic, *residues], certificate, *variables, order='grevlex', domain=QQ)
    if list(quintic) == [1]:
        return 'all-cap quintic'

    # The last test needs the actual signed exponent scale, even though
    # the preceding homogeneous equations can normalize it to one.
    scaled = groebner([*quintic, reciprocal*scale - 1], reciprocal, certificate, scale,
                      *variables, order='grevlex', domain=QQ)
    return jets['direct_series']['sixth_order'](colors, exponents, scale, scaled)


def calibrate():
    a, b, c = symbols('a b c')
    fixtures = (
        ((0, 1, 2, 0, 1, 2), (a, b, c, -a, -b, -c)),
        ((0, 1, 2, 1, 0, 2, 0, 1), (a-b, c, b-c, -c, -a, c-b, b, b-c)),
    )
    for colors, exponents in fixtures:
        for degree in (3, 4, 5):
            direct = jets['mixed_coefficients'](colors, exponents, degree)
            fast = mixed_coefficients(colors, exponents, (a, b, c), degree)
            assert direct.keys() == fast.keys()
            assert all(expand(fast[word]-value) == 0 for word, value in direct.items())
    print('Checked truncated series against direct symbolic expansions.', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('lattices', type=Path, nargs='?')
    parser.add_argument('--shard', type=int, nargs=2, default=(0, 1), metavar=('INDEX', 'COUNT'))
    args = parser.parse_args()
    index, count = args.shard
    if not 0 <= index < count:
        parser.error('Require 0 <= INDEX < COUNT.')
    if args.lattices is None:
        calibrate()
        return
    counts = Counter()
    with args.lattices.open() as records:
        for number, line in enumerate(records):
            if number % count != index:
                continue
            pattern, *vectors = line.split()
            if not vectors or any(len(v) != len(pattern) for v in vectors):
                parser.error(f'Invalid basis on input line {number + 1}.')
            basis = tuple(tuple(decode[c] for c in row) for row in vectors)
            outcome = test(tuple(map(int, pattern)), basis)
            counts[outcome if isinstance(outcome, str) else outcome[0]] += 1
            print(number, pattern, len(basis), outcome, flush=True)
    print('finished', index, dict(counts), flush=True)


if __name__ == '__main__':
    main()
