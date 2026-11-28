"""Exact coefficient and numerical controls for the reciprocal bound."""

from fractions import Fraction
from math import factorial


def exp_prefix(x, last):
    return sum(x**k/factorial(k) for k in range(last+1))


def main():
    # The two trace numerators, in increasing degree in d.
    delta_cube = (1, 0, -3, 0, 3, 0, -1)
    fourth = (0, 0, 0, 0, 1, 0, 0)
    trace_x = tuple(a-b for a, b in zip(fourth, delta_cube))
    trace_y = tuple(a+b for a, b in zip(fourth, delta_cube))
    assert sum(map(abs, trace_x)) == 7
    assert sum(map(abs, trace_y)) == 9
    assert 2 + 6*2 + 6*2 == 26

    e_upper = exp_prefix(Fraction(1), 4) + Fraction(1, 120)*Fraction(6, 5)
    assert e_upper < Fraction(11, 4)
    assert Fraction(11,4)*Fraction(20,19) < 3
    assert exp_prefix(Fraction(9,8), 4) > 3
    assert exp_prefix(Fraction(7,10), 4) > 2
    assert Fraction(1,21) > Fraction(1,32)
    assert 4*Fraction(9,8) + Fraction(7,20) < 5
    assert Fraction(3,2)**2 > 2

    assert 4*31*(32*5)**3 < 10**9
    assert 5*10**9 + 6 < 2**40
    assert 52**6 < 2**40
    assert 52 > 3**3
    assert 3 + 20*Fraction(2,3) > 16
    assert 3**5 < 16**2
    assert Fraction(2**20, 28**3) > 2080*Fraction(4,15)**3
    print('Trace coefficient budgets and the explicit phase cutoff pass exactly.')


if __name__ == '__main__':
    main()
