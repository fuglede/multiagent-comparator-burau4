"""Explore necessary cubic and quartic conditions on the deletion lattices."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, groupby
from math import factorial
from pathlib import Path
from runpy import run_path

from sympy import Matrix, QQ, Rational, expand, factor_list, groebner, symbols

search = run_path(str(Path(__file__).with_name('capped-boundary-deletions.py')))
slopes = (Matrix([[-2, 1, 1], [0, 1, 0], [0, 0, 1]]),
          Matrix([[1, 0, 0], [1, -2, 1], [0, 0, 1]]),
          Matrix([[1, 0, 0], [0, 1, 0], [1, 1, -2]]))
parameters = symbols('a b c d e f g h i j k')
certificate = symbols('inv')


@cache
def slope_word(word):
    matrix = Matrix.eye(3)
    for letter in word:
        matrix *= slopes[letter]
    return tuple(matrix)


def mixed_coefficients(colors, exponents, degree):
    coefficients = defaultdict(lambda: 0)
    for indices in combinations_with_replacement(range(len(colors)), degree):
        word = tuple(colors[i] for i in indices)
        if len(set(word)) < 3:
            continue
        multiplicity = 1
        for j in set(indices):
            multiplicity *= factorial(indices.count(j))
        coefficient = Rational(1, multiplicity)
        for i in indices:
            coefficient *= exponents[i]
        coefficients[word] += coefficient
    return {word: result for word, value in coefficients.items() if (result := expand(value)) != 0}


def fourth_coefficients(coefficients):
    words = defaultdict(lambda: 0)
    for word, value in coefficients.items():
        count = word.count(2)
        for i in range(1 << count):
            ones = {j for j in range(count) if i >> j & 1}
            current = 0
            target = []
            for letter in word:
                if letter == 2:
                    target.append(int(current in ones))
                    current += 1
                else:
                    target.append(letter)
            words[tuple(target)] += (-1)**count * value
    return tuple(words.values())


def matrix_coefficients(coefficients):
    terms = [0] * 9
    for word, value in coefficients.items():
        terms = [a + b * value for a, b in zip(terms, slope_word(word))]
    return terms


def normalized_linear(expr):
    return expand(expr).as_content_primitive()[1]


def reduce_constraints(equations, exponents, variables):
    while True:
        if any(e == 0 for e in exponents):
            return None
        required = {normalized_linear(e) for e in exponents}
        reduced = []
        for equation in dict.fromkeys(equations):
            e = expand(equation)
            if not e:
                continue
            if e.is_number:
                return None
            _, factors = factor_list(e)
            essential = tuple(f for f, _ in factors if f not in required and -f not in required)
            if not essential:
                return None
            product = 1
            for factor in essential:
                product *= factor
            reduced.append(expand(product))
        linear = next(((p, v) for p in reduced for v in variables
                       if p.diff(v) != 0 and p.diff(v).is_number), None)
        if linear is None:
            return reduced, exponents, variables
        polynomial, variable = linear
        replacement = -polynomial.subs(variable, 0)/polynomial.diff(variable)
        exponents = tuple(expand(e.subs(variable, replacement)) for e in exponents)
        equations = tuple(p.subs(variable, replacement) for p in reduced)
        variables = tuple(v for v in variables if v != variable)


def test(colors, basis):
    variables = parameters[:len(basis)]
    exps = tuple(sum(c*v for c, v in zip(row, variables)) for row in zip(*basis))
    cubic = mixed_coefficients(colors, exps, 3)
    c = reduce_constraints(tuple(cubic.values()), exps, variables)
    if c is None:
        return 'cubic'
    equations, exps, variables = c
    fourth = mixed_coefficients(colors, exps, 4)
    c = reduce_constraints((*equations, *fourth_coefficients(fourth), *matrix_coefficients(fourth)),
                           exps, variables)
    if c is None:
        return 'quartic'
    equations, exps, variables = c
    if not equations:
        return 'needs additional jets'
    first = exps[0]
    pivot = next(p for p in variables if first.diff(p) != 0)
    substitution = (1-first.subs(pivot, 0))/first.diff(pivot)
    variables = tuple(v for v in variables if v != pivot)
    equations = [expand(p.subs(pivot, substitution)) for p in equations]
    exps = [expand(p.subs(pivot, substitution)) for p in exps]
    denominator = 1
    for p in dict.fromkeys(exps):
        denominator *= p
    basis = groebner([*equations, certificate * denominator - 1], certificate, *variables,
                     order='grevlex', domain=QQ)
    return 'saturated quartic' if list(basis) == [1] else ('retained', tuple(basis))


def laurent_jet(matrix, degree):
    def falling(x):
        value = 1
        for n in range(degree):
            value *= x-n
        return value // factorial(degree)

    return tuple(sum(falling(d)*c for d, c in p.items()) for row in matrix for p in row)


def calibrate():
    artin = search['artin']
    commutator = artin['commutator']
    inverse = artin['inverse']
    first = commutator(commutator((1,), (2,)), (3,))
    second = commutator(first, (1, 2, 3))
    for spelling, degree in ((first, 3), (second, 4), (inverse(second), 4)):
        spelling = artin['reduce_word'](spelling)
        assert spelling and all(not artin['reduce_word'](l for l in spelling if abs(l) != i)
                                for i in (1, 2, 3))
        runs = tuple((abs(l)-1, (1 if l > 0 else -1) * len(tuple(letters)))
                     for l, letters in groupby(spelling))
        colors, exponents = tuple(zip(*runs))
        if degree == 4:
            assert not search['fourth_spelling'](spelling)
            assert not mixed_coefficients(colors, exponents, 3)
        coefficients = mixed_coefficients(colors, exponents, degree)
        direct = search['push']['exact_matrix'](colors, exponents)
        assert tuple(matrix_coefficients(coefficients)) == laurent_jet(direct, degree)
    print('Checked cubic and quartic coefficients on three exact deletion controls.', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('minimum', type=int)
    parser.add_argument('maximum', type=int)
    args = parser.parse_args()
    if not 9 <= args.minimum <= args.maximum:
        parser.error('Require 9 <= MINIMUM <= MAXIMUM.')
    calibrate()
    for size in range(args.minimum, args.maximum+1):
        counts = Counter()
        for pattern in search['push']['color_patterns'](size):
            if min(pattern.count(c) for c in range(3)) < 3:
                continue
            counts['patterns'] += 1
            for base, basis in search['deletion_lattices'](pattern):
                assert not any(base)
                result = test(pattern, basis)
                label = result[0] if isinstance(result, tuple) else result
                counts[label] += 1
                print(size, ''.join(map(str, pattern)), len(basis), result, flush=True)
        print('finished', size, dict(counts), flush=True)


if __name__ == '__main__':
    main()
