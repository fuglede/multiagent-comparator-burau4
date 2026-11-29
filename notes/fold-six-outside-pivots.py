"""Check the six-pivot exclusions over the rationals with SymPy."""

from fractions import Fraction
from itertools import product
from math import comb, factorial
from pathlib import Path
from runpy import run_path

from sympy import QQ, factor_list, groebner
from sympy.polys.rings import ring


ORDER = 6
RING, a, x, y, f = ring("a,x,y,f", QQ)
A, X, Y, F = RING.symbols
CASES = {
    "positions 2,3": (a, RING(2), RING(2), x, y, f),
    "positions 2,4": (a, RING(2), x, RING(-2), y, f),
    "positions 2,5": (a, RING(2), x, y, RING(2), f),
    "positions 3,4": (a, x, RING(-2), RING(-2), y, f),
    "consecutive triple": (a, x, 2-x-y, y, RING(2), f),
}


def multiply_jet(left, right):
    return [sum(comb(order, j)*left[j]*right[order-j] for j in range(order+1))
            for order in range(ORDER+1)]


def derivatives(powers):
    zero = [RING.zero]*(ORDER+1)
    # P = lambda^2 + 2 lambda + 3 + 2 lambda^-1 + lambda^-2.
    p = [2**j + 2 + 2*(-1)**j + (-2)**j + (3 if j == 0 else 0)
         for j in range(ORDER+1)]
    one_minus_p = [(1 if j == 0 else 0)-value for j, value in enumerate(p)]
    row = [[RING.one, *zero[1:]], zero, zero]
    for j, m in enumerate(powers):
        arm = j % 2
        if arm == 1:
            m = -m
        increment = [RING.zero, *[m**n for n in range(1, ORDER+1)]]
        upper = multiply_jet(row[arm], multiply_jet(p, increment))
        lower = multiply_jet(row[2], multiply_jet(one_minus_p, increment))
        shared = [u+v for u, v in zip(upper, lower)]
        row[arm] = [u+v for u, v in zip(row[arm], shared)]
        row[2] = [u+v for u, v in zip(row[2], shared)]
        row[1-arm] = multiply_jet(row[1-arm], [(-m)**n for n in range(ORDER+1)])
    return row[1]


def check_elimination(powers, jets):
    exponents = tuple(m.as_expr() for m in powers)
    total = sum(exponents[::2])
    constant = sum(exponents[j]*sum(exponents[:j:2]) for j in range(1,len(exponents)-1,2))
    assert jets[0] == jets[1] == 0
    assert jets[2].as_expr().expand() == 144*(constant + total*F).expand()
    assert total != 0 and constant != 0
    excluded = {factor for term in (*exponents[:-1],total,constant)
                for factor, _ in factor_list(term, A, X, Y)[1]}
    constraints = []
    for jet in jets[3:]:
        coefficients = list(reversed(jet.as_expr().as_poly(F).all_coeffs()))
        degree = len(coefficients)-1
        numerator = sum(coefficient*(-constant)**j * total**(degree-j)
                        for j, coefficient in enumerate(coefficients))
        content, factors = factor_list(numerator, A, X, Y)
        if content == 0:
            continue
        # A zero of the jet is a zero of the square-free product after
        # removing factors that are nonzero by the pivot hypotheses.
        constraint = 1
        for factor, _ in factors:
            if factor not in excluded:
                constraint *= factor
        constraints.append(constraint)
    nonzero_product = 1
    for factor in excluded:
        nonzero_product *= factor
    basis = groebner(constraints, A, X, Y, domain=QQ, order="grevlex")
    _, remainder = basis.reduce(nonzero_product**2)
    assert remainder == 0
    return len(basis)


def original_derivatives(powers, pairing):
    word = [2]
    for i, m in enumerate(powers):
        direction = 1 if m >= 0 else -1
        stable = -2 if i % 2 == 0 else 2
        word.extend([direction]*abs(m))
        word.extend([stable, stable])
    # The original pairing is (exp(x)-1) times the normalized entry.
    exact = pairing(tuple(word), 1)
    coefficients = []
    for order in range(ORDER+1):
        original = Fraction(sum(c*(-1)**(d % 2)*d**(order+1) for d, c in exact.items()),
                            factorial(order+1))
        corrections = sum(c / factorial(order+1-j) for j, c in enumerate(coefficients))
        coefficients.append(original-corrections)
    return [value*factorial(order) for order, value in enumerate(coefficients)]


def check_original(powers, jets, pairing):
    checked = 0
    for point in product(range(ORDER+1), repeat=4):
        if sum(point) > ORDER:
            continue
        substitutions = list(zip(RING.gens, map(QQ, point)))
        values = [int(term.evaluate(substitutions)) for term in powers]
        symbolic = [jet.evaluate(substitutions) for jet in jets]
        assert original_derivatives(values, pairing) == symbolic
        checked += 1
    return checked


if __name__ == "__main__":
    pairing = run_path(str(Path(__file__).with_name("fold-outer-pairing-hnn.py")))["pairing"]
    for name, powers in CASES.items():
        jets = derivatives(powers)
        basis_size = check_elimination(powers, jets)
        checked = check_original(powers, jets, pairing)
        print(f"{name}: zero rational remainder, {basis_size} basis polynomials, "
              f"{checked} original Artin products.", flush=True)
