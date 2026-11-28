#!/usr/bin/env python3
"""Replay identities for the unrestricted five-arc palindromic connector."""
from collections import Counter


class Laurent:
    """Sparse Laurent polynomials on six independent variables."""
    def __init__(self, terms):
        self.terms = {powers: c for powers, c in terms.items() if c}

    def __add__(self, other):
        terms = Counter(self.terms)
        terms.update(other.terms)
        return Laurent(terms)

    def __neg__(self):
        return Laurent({powers: -c for powers, c in self.terms.items()})

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        terms = Counter()
        for left, a in self.terms.items():
            for right, b in other.terms.items():
                powers = tuple(i+j for i, j in zip(left, right))
                terms[powers] += a*b
        return Laurent(terms)

    def __eq__(self, other):
        return self.terms == other.terms

    def bar(self):
        return Laurent({tuple(-i for i in powers): c for powers, c in self.terms.items()})

    def norm(self):
        return self * self.bar()


def constant(n):
    return Laurent({(0,)*6: n})


def variable(j):
    return Laurent({tuple(int(i == j) for i in range(6)): 1})


zero, one, two = map(constant, (0, 1, 2))
z, middle, center = map(variable, range(3))
s = -z-z.bar()
d = s-one
q0 = one+z
delta = one-d*d
swap = ((zero, one, zero), (one, zero, zero), (zero, zero, one))
e1 = (one, zero, zero)


def dot(left, right):
    return sum((a*b for a, b in zip(left, right)), zero)


def apply(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def turn(phase):
    return ((one, zero, zero), (zero, d, s*q0.bar()*phase),
            (zero, q0*phase.bar(), -d))


def connector(phases, vector=e1):
    vector = apply(swap, vector)
    for phase in reversed(phases):
        vector = apply(swap, apply(turn(phase), vector))
    return vector


def power(poly, n):
    result = one
    for _ in range(n):
        result *= poly
    return result


def z_power(exponent):
    return Laurent({(exponent, 0, 0, 0, 0, 0): 1})


def geometric(n):
    return sum((z_power(i) for i in range(n)), zero)


def radial_first(j):
    return one-z_power(1-j)*power(geometric(j), 2)


def check_frame():
    assert delta == s*q0*q0.bar()
    axis_T = (zero, -q0.bar(), one)
    assert dot((axis_T[0].bar(), axis_T[1].bar(), s*axis_T[2].bar()), axis_T) == two
    axis_P = connector((one, middle), (zero, -center*q0.bar(), one))
    alpha = -d*q0.bar()*(center+s)
    assert axis_P[0] == alpha
    first_column = connector((one, middle, center, middle, one))
    assert first_column[0] == one-alpha.norm()
    assert first_column[0] == power(d, 5)+power(delta, 2)-d*d*delta*(center+center.bar())

    uniform = connector((one,)*5)
    assert connector((one, middle, one, middle, one)) == (uniform[0], middle*uniform[1], uniform[2])
    radial = e1
    for j in range(1, 7):
        radial = apply(swap, apply(turn(one), radial))
        target = (radial_first(j), radial_first(j-1),
                  z_power(2-j)*geometric(j)*geometric(j-1))
        assert radial == target
    assert uniform == radial
    assert uniform[0] == -z_power(-5)*geometric(5)*geometric(7)
    axis = (one, -one, zero)
    for _ in range(3):
        axis = apply(swap, apply(turn(one), axis))
    assert axis == (z_power(-3)*geometric(7), z_power(-2)*geometric(5),
                    -z_power(-2)*geometric(6))
    assert tuple(sum(entry.terms.values()) for entry in axis) == (7, 5, -6)
    print("Checked the symbolic palindrome, both overlap formulas, and the radial and axis columns.")


def check_product_identities():
    a, a_bar, b, b_bar, r2, r2_bar = map(variable, range(6))
    norm_alpha = a*a_bar
    # The normalized r-axis has J-norm two.
    first_diagonal = -a*(-a_bar+b_bar*r2_bar-r2_bar*(-a_bar*r2+two*b_bar))
    assert first_diagonal == norm_alpha*(one-r2*r2_bar)+a*b_bar*r2_bar

    E, F, R = map(variable, range(3))
    L = two-two*E-F+E*R
    assert L*F-power(one-E, 2) == E*F*R-power(E+F-one, 2)
    print("Checked the first diagonal expansion and the norm-product elimination.")


def trim(poly):
    result = list(poly)
    while result and not result[-1]:
        result.pop()
    return tuple(result)


def product_poly(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return trim(result)


def difference(left, right):
    result = [0]*max(len(left), len(right))
    for i, a in enumerate(left):
        result[i] += a
    for i, b in enumerate(right):
        result[i] -= b
    return trim(result)


def gcd_mod(left, right, prime):
    while right:
        remainder = list(left)
        inverse = pow(right[-1], -1, prime)
        while len(remainder) >= len(right):
            shift = len(remainder)-len(right)
            leading = remainder[-1]*inverse % prime
            for i, c in enumerate(right):
                remainder[i+shift] = (remainder[i+shift]-leading*c) % prime
            remainder = list(trim(remainder))
        left, right = right, tuple(remainder)
    return tuple(c*pow(left[-1], -1, prime) % prime for c in left)


def check_degree_calibration():
    previous, current = (2,), (0, 1)
    ring_d, one_minus_d = (-1, -1), (2, 1)
    for h in range(1, 101):
        norm_f = difference((1, 0, 1), (0,)+current)
        current, previous = difference((0,)+current, previous), current
        E = product_poly(product_poly(ring_d, ring_d), product_poly(one_minus_d, norm_f))
        if h == 1:
            assert norm_f == (1,)
            # Expressed in d, 1-E = 1-d^2+d^3.
            assert tuple(1-y*y+y*y*y for y in (-1, 1)) == (-1, 1)
            continue

        first, second = [0]*(h+2), [0]*(h+2)
        first[0], first[2], first[h+1] = -1, -1, 1
        second[0], second[h-1], second[h+1] = 1, -1, -1
        gcd = gcd_mod(tuple(first), tuple(second), 1009)
        extra = int(h % 6 == 0)
        assert gcd == ((1, 1008, 1) if extra else (1,))
        assert len(norm_f)-1 == h+1
        assert len(E)-1 == h+4
        assert 2+2*extra < h+3-extra
    print("Calibrated the reciprocal gcd and degree bounds for gaps 1 through 100.")


if __name__ == "__main__":
    check_frame()
    check_product_identities()
    check_degree_calibration()
