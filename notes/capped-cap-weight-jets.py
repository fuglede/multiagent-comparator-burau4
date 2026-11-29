"""Apply the five cap conditions and exact sixth-order tests to circulation bases."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache, partial
from math import factorial
from pathlib import Path
from runpy import run_path

from sympy import Matrix, Poly, QQ, expand, groebner, hessian, symbols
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


def rational_root_obstruction(equations):
    """Find a univariate necessary condition without a rational root."""
    for equation in equations:
        if len(equation.free_symbols) == 1:
            variable = next(iter(equation.free_symbols))
            if not Poly(equation, variable, domain=QQ).ground_roots():
                return equation
    return None


def semidefinite_constraints(equations):
    """Extract linear necessary conditions from semidefinite affine quadratics."""
    homogenizer = symbols('homogenizer')
    constraints = set()
    for equation in equations:
        if not equation.free_symbols:
            continue
        variables = tuple(sorted(equation.free_symbols, key=str))
        polynomial = Poly(equation, *variables, domain=QQ)
        if polynomial.total_degree() != 2:
            continue
        homogeneous = polynomial.homogenize(homogenizer)
        matrix = hessian(homogeneous.as_expr(), (*variables, homogenizer)) / 2
        if matrix.is_positive_semidefinite or (-matrix).is_positive_semidefinite:
            constraints.update(p for p in matrix * Matrix([*variables, 1]) if p)
    return tuple(sorted(constraints, key=str))


def nonzero_product(exponents, variables):
    """Use one factor for each distinct affine hyperplane to be removed."""
    denominator = 1
    for exponent in dict.fromkeys(Poly(e, *variables, domain=QQ).monic().as_expr()
                                  for e in exponents if e.free_symbols):
        denominator *= exponent
    return denominator


def fifth_conditions(colors, exponents, variables):
    fifth = mixed_coefficients(colors, exponents, variables, 5)
    equations = tuple(jets['peripheral_coefficients'](fifth).values())
    for cap in range(5):
        equations += jets['matrix_coefficients'](fifth, lambda word: slope_product(cap, word))
    return dict.fromkeys(p for equation in equations if (p := expand(equation)))


def test(colors, basis, basis_for=groebner, *, combined=False):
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
    denominator = nonzero_product(exponents, variables)
    options = {'order': 'grevlex', 'domain': QQ}
    if combined:
        fifth = fifth_conditions(colors, exponents, variables)
        quintic = basis_for([*equations, *fifth], certificate, *variables, **options,
                            saturated_by=(certificate, denominator))
        if list(quintic) == [1]:
            return 'joint quintic'
        if (obstruction := rational_root_obstruction(quintic)) is not None:
            return 'quintic rational', obstruction
    else:
        quartic = basis_for([*equations, certificate*denominator - 1], certificate, *variables, **options)
        if list(quartic) == [1]:
            return 'saturated quartic'
        fifth = fifth_conditions(colors, exponents, variables)
        residues = [residue for equation in fifth if (residue := quartic.reduce(equation)[1])]
        quintic = basis_for([*quartic, *residues], certificate, *variables, **options)
        if list(quintic) == [1]:
            return 'all-cap quintic'

    # The last test needs the actual signed exponent scale, even though
    # the preceding homogeneous equations can normalize it to one.
    scaled = basis_for([*quintic, reciprocal*scale - 1], reciprocal, certificate, scale,
                       *variables, **options)
    outcome = jets['direct_series']['sixth_order'](colors, exponents, scale, scaled, basis_for)
    if isinstance(outcome, tuple):
        obstruction = rational_root_obstruction(outcome[1])
        if obstruction is not None:
            return 'sixth rational', obstruction
        linear = semidefinite_constraints(outcome[1])
        if linear:
            strengthened = basis_for([*outcome[1], *linear], *scaled.gens, **options)
            if list(strengthened) == [1]:
                return 'sixth semidefinite', linear
            return 'retained', tuple(strengthened)
    return outcome


def calibrate(singular=None):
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
    quadratic = a**2 - a/3 + QQ(2, 3)
    assert rational_root_obstruction((a+b, a**2-1, quadratic)) == quadratic
    assert rational_root_obstruction((a+b, a**2-1)) is None
    assert nonzero_product((a, -a, 2*b-1, 1-2*b, 2*c/c), (a, b, c)) == a*(b-1/QQ(2))
    assert set(semidefinite_constraints(((a+1)**2+b**2, a**2-b**2))) == {a+1, b}
    print('Checked truncated series against direct symbolic expansions.', flush=True)
    if singular is not None:
        equations = [a**4-b*c+c**2-1, b**3+a*b-c, a*b*c-1, a/2-b/3+c**2]
        options = {'order': 'grevlex', 'domain': QQ}
        for polys in (equations, equations[:-1], equations[:1], [a/2-b/3+c**2]):
            assert set(singular(polys, a, b, c, **options)) == set(groebner(polys, a, b, c, **options))
        core = [a*b]
        product = a*(a+b)
        expected = groebner([*core, c*product-1], c, a, b, **options)
        actual = singular(core, c, a, b, **options, saturated_by=(c, product))
        assert set(actual) == set(expected)
        print('Checked both rational basis engines and the combined saturation.', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('lattices', type=Path, nargs='?')
    parser.add_argument('--shard', type=int, nargs=2, default=(0, 1), metavar=('INDEX', 'COUNT'))
    parser.add_argument('--singular', nargs='?', const='Singular', metavar='EXECUTABLE',
                        help='use Singular to combine the quartic and quintic constraints')
    args = parser.parse_args()
    index, count = args.shard
    if not 0 <= index < count:
        parser.error('Require 0 <= INDEX < COUNT.')
    combined = args.singular is not None
    basis_for = groebner
    if combined:
        backend = run_path(str(notes / 'capped-singular-basis.py'))
        basis_for = partial(backend['groebner'], executable=args.singular)
    if args.lattices is None:
        calibrate(basis_for if combined else None)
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
            outcome = test(tuple(map(int, pattern)), basis, basis_for, combined=combined)
            counts[outcome if isinstance(outcome, str) else outcome[0]] += 1
            print(number, pattern, len(basis), outcome, flush=True)
    print('finished', index, dict(counts), flush=True)


if __name__ == '__main__':
    main()
