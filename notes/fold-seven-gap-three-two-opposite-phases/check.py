"""Exact prefix, irreducibility, and local norm controls for opposite phases."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path


shared = Path(__file__).resolve().parents[1] / 'fold-seven-gap-palindromic-three-connector' / 'check_overlap.py'
engine = run_path(str(shared))
trim, multiply, add, negate, divide, possible_degrees, phis = (
    engine[name] for name in ('trim', 'multiply', 'add', 'negate', 'integer_divide', 'possible_degrees', 'PHIS')
)
D3 = (1, 1, 1)
D4 = (1, 1, 1, 1)
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)


def binomial(degree, low, high):
    return (low,) + (0,)*(degree-1) + (high,)


def check_prefix(high_degree, low_degree, sign):
    high = binomial(high_degree, 1, -1)
    low = binomial(low_degree, -sign, sign)
    target = multiply(high, low)
    states = [((1,), (-sign,), 2)]
    for degree in range(1, len(target)):
        next_states = []
        for a, b, weight in states:
            cross = sum(a[i]*b[degree-i] for i in range(1, degree))
            for x in (-1, 0, 1):
                y = target[degree] - cross + sign*x
                new_weight = weight + x*x + y*y
                if new_weight <= 4:
                    next_states.append((a+(x,), b+(y,), new_weight))
        states = next_states
    swapped = (tuple(-sign*c for c in low), tuple(-sign*c for c in high), 4)
    assert {(trim(a), trim(b), weight) for a, b, weight in states} == {(high, low, 4), swapped}
    print(f'Prefix length {len(target)}, sign {sign}: exactly two weight-four splits.')


def certify_irreducible(polynomial):
    degrees = set(range(1, len(polynomial)-1))
    witnesses = []
    assert polynomial[-1] == 1
    for prime in PRIMES:
        result = possible_degrees(polynomial, prime)
        if result is not None:
            allowed, factor_degrees = result
            next_degrees = degrees & allowed
            if next_degrees != degrees:
                witnesses.append((prime, factor_degrees))
            degrees = next_degrees
        if not degrees:
            break
    assert not degrees, (polynomial, degrees)
    return witnesses


def remove_seventh_factor(polynomial, occurs):
    quotient, remainder = divide(polynomial, phis[7])
    assert (not remainder) == occurs
    return quotient if occurs else polynomial


def quadratic_norm_coefficient(polynomial):
    value, first, second = (
        sum(c*(-1)**i*i**order for i, c in enumerate(polynomial))
        for order in range(3)
    )
    assert abs(value) == 1
    return first*first - value*second


def check_small_odd():
    for h in range(1, 12):
        r = 2*h + 1
        for sign in (-1, 1):
            polynomial = add((0,)*h + D4, tuple(sign*c for c in D3))
            assert quadratic_norm_coefficient(polynomial) == 2 + 2*sign*(-1)**h*r
            residual = remove_seventh_factor(polynomial, sign == 1 and r%7 == 0)
            if residual == (1,):
                assert r == 7 and sign == 1
                print(f'Odd r={r}, sign {sign}: the factor is exactly Phi7.')
            else:
                witnesses = certify_irreducible(residual)
                print(f'Odd r={r}, sign {sign}: modular factor degrees {witnesses}.')


def check_small_even():
    for r in range(2, 22, 2):
        polynomial = add((0,)*(r-1) + multiply(D4, D4), negate(multiply(D3, D3)))
        residual = remove_seventh_factor(polynomial, r%7 == 0)
        witnesses = certify_irreducible(residual)
        print(f'Even r={r}: modular factor degrees {witnesses}.')


def main():
    assert add(multiply(D4, D4), (0,)+negate(multiply(D3, D3))) == phis[7]
    assert quadratic_norm_coefficient(phis[7]) == -12
    assert Fraction(33,49)**2 * (2 + 2*Fraction(3,7)**2) > 1
    for sign in (-1, 1):
        check_prefix(4, 3, sign)
        check_prefix(8, 6, sign)
    check_small_odd()
    check_small_even()


if __name__ == '__main__':
    main()
