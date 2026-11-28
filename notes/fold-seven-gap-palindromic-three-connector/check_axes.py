"""Exact all-phase Laurent identities for a palindromic 3/2 connector split.

Each exponent is an affine form on z,a1,a2,c1,c2. Polynomial equality
checks all integer phases by specialization of the auxiliary variables.
"""

from collections import defaultdict


class Laurent:
    zero_exponent = (0, 0, 0, 0, 0)

    def __init__(self, terms):
        self.terms = {exponent: coefficient for exponent, coefficient in terms.items() if coefficient}

    @classmethod
    def constant(cls, value):
        return cls({cls.zero_exponent: value})

    @classmethod
    def variable(cls, index):
        return cls({tuple(int(i == index) for i in range(5)): 1})

    def __add__(self, other):
        result = defaultdict(int, self.terms)
        for exponent, coefficient in other.terms.items():
            result[exponent] += coefficient
        return Laurent(result)

    def __neg__(self):
        return Laurent({exponent: -coefficient for exponent, coefficient in self.terms.items()})

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        result = defaultdict(int)
        for left, a in self.terms.items():
            for right, b in other.terms.items():
                exponent = tuple(x + y for x, y in zip(left, right))
                result[exponent] += a * b
        return Laurent(result)

    def __eq__(self, other):
        return self.terms == other.terms

    def bar(self):
        return Laurent({
            tuple(-power for power in exponent): coefficient
            for exponent, coefficient in self.terms.items()
        })

    def norm(self):
        return self * self.bar()


zero = Laurent.constant(0)
one = Laurent.constant(1)
two = Laurent.constant(2)
z, a1, a2, c1, c2 = map(Laurent.variable, range(5))
s = -z - z.bar()
d = s - one
q0 = one + z
delta = one - d * d
J = (one, one, s)
S = [[zero, one, zero], [one, zero, zero], [zero, zero, one]]


def product(left, right):
    return [[sum((left[i][k] * right[k][j] for k in range(3)), zero)
             for j in range(len(right[0]))] for i in range(3)]


def T(phase):
    return [[one, zero, zero],
            [zero, d, s * q0.bar() * phase],
            [zero, q0 * phase.bar(), -d]]


def connector(*phases):
    result = S
    for phase in phases:
        result = product(product(result, T(phase)), S)
    return result


def column(matrix):
    return tuple(row[0] for row in matrix)


def pairing(left, right):
    return sum((x.bar() * weight * y for x, weight, y in zip(left, J, right)), zero)


def reflection(axis):
    assert pairing(axis, axis) == two
    return [[(one if i == j else zero) - axis[i] * axis[j].bar() * J[j]
             for j in range(3)] for i in range(3)]


P = connector(a1, a2, a1)
P0 = connector(c1, c2, c1)
Q = connector(c1, c2)
Qinverse = connector(c2, c1)
p = d * d - d * delta
phase_difference = c1 * c2.bar()
q = delta * phase_difference
u = column(Qinverse)
assert column(P) == (p, delta * a2 * a1.bar(), d * s * q0 * a1.bar())
assert column(P0) == (p, delta * c2 * c1.bar(), d * s * q0 * c1.bar())
assert Q[0][0] == q
assert u == (q.bar(), d, -d * q0 * c1.bar())
w = q.bar() - p
assert delta - p == Laurent({(i, 0, 0, 0, 0): 1 for i in range(-3, 4)})

g = one - q.norm()
n = (zero, s * u[2].bar(), -u[1].bar())
eta0 = s * s * d * q0 * c1.bar()
assert g == d * d * (one + delta)
assert pairing(n, n) == s * g
assert pairing(n, u) == zero
assert one - p.norm() - q.norm() == d * d * delta * s * s
assert eta0.norm() == s * (one - p.norm() - q.norm())

first_axis = (one, -d, -q0 * c1.bar())
second_axis = (w, d - q, -d * q0 * (c1.bar() + s * c2.bar()))
for axis, b, eta in ((first_axis, w.bar(), eta0),
                     (second_axis, one, phase_difference * eta0)):
    a = axis[0]
    assert pairing(u, axis) == b
    assert a * b.bar() == w
    assert pairing(n, axis) == eta
    assert g * axis[1] == d * (b - q * a - eta * q0.bar() * c1)

first_G = reflection(first_axis)
assert first_G == product(product(T(c1), S), T(c1))
assert column(product(product(T(c1), first_G), Qinverse)) == column(P0)
assert column(product(Q, [[value] for value in second_axis])) == (one, -d, -q0 * c2.bar())
assert product(product(Q, reflection(second_axis)), Qinverse) == product(product(T(c2), S), T(c2))

B = product(T(one), S)
nilpotent = [[Laurent.constant(sum(entry.terms.values()) - int(i == j))
              for j, entry in enumerate(row)] for i, row in enumerate(B)]
square = product(nilpotent, nilpotent)
assert nilpotent[1][0] == Laurent.constant(-3)
assert square[1][0] == Laurent.constant(-2)
assert product(nilpotent, square) == [[zero]*3 for _ in range(3)]
print("Verified both axes and connector image formulas for all five symbolic exponents.")
