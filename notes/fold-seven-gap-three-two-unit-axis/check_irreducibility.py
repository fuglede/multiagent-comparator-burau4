"""Replay the small-gap irreducibility and large-gap prefix certificates."""

from itertools import product
from pathlib import Path
from runpy import run_path


checker = Path(__file__).resolve().parents[1] / 'fold-seven-gap-palindromic-three-connector' / 'check_overlap.py'
helpers = run_path(str(checker))
PHIS = helpers['PHIS']
integer_divide = helpers['integer_divide']
possible_degrees = helpers['possible_degrees']
trim = helpers['trim']


def check_prefixes():
    target = (1, -1, 0, -1, 1)
    states = [((1,), (1,), 2)]
    for degree in range(1, 5):
        next_states = []
        for a, b, weight in states:
            cross = sum(a[i]*b[degree-i] for i in range(1, degree))
            for x, y in product((-1, 0, 1), repeat=2):
                new_weight = weight+x*x+y*y
                if new_weight <= 4 and x+y+cross == target[degree]:
                    next_states.append((a+(x,), b+(y,), new_weight))
        states = next_states
    first = (1, -1)
    second = (1, 0, 0, -1)
    assert {(trim(a), trim(b), weight) for a, b, weight in states} == {
        (first, second, 4), (second, first, 4),
    }
    print('Length five prefixes give only the two expected weight-four splits.')


def check_small_gaps():
    for gap, prime in zip(range(2, 8), (3, 2, 2, 2, 3, 2)):
        polynomial = (-1, -1, -1) + (0,)*(gap-2) + (1,)
        for order, divides in ((2, gap%2 == 1), (4, gap%4 == 0)):
            quotient, remainder = integer_divide(polynomial, PHIS[order])
            assert (not remainder) == divides
            if divides:
                polynomial = quotient
        result = possible_degrees(polynomial, prime)
        degree = len(polynomial)-1
        assert result == ({0, degree}, [degree])
        print(f'Gap {gap}, residual degree {degree}: irreducible modulo {prime}.')


if __name__ == '__main__':
    check_prefixes()
    check_small_gaps()
