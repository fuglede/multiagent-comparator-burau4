"""Exact all-phase Laurent identities for a unit axis in a 3/2 connector split.

Each exponent is an affine form on z,a1,a2,a3,c1,c2. Polynomial equality
checks all integer phases by specialization of the auxiliary variables.
"""

from collections import defaultdict


class Laurent:
    zero_exponent = (0, 0, 0, 0, 0, 0)

    def __init__(self, terms):
        self.terms = {exponent: coefficient for exponent, coefficient in terms.items() if coefficient}

    @classmethod
    def constant(cls, value):
        return cls({cls.zero_exponent: value})

    @classmethod
    def variable(cls, index):
        return cls({tuple(int(i == index) for i in range(6)): 1})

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
z, a1, a2, a3, c1, c2 = map(Laurent.variable, range(6))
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


P = connector(a1, a2, a3)
Q = connector(c1, c2)
Qinverse = connector(c2, c1)
r = a1 * a3.bar()
phase = c1 * r
P0 = connector(phase, c2, c1)
p = d * d - d * delta * r
q = delta * c1 * c2.bar()
u = column(Qinverse)
v0 = (delta, d*q0*(d+r.bar()))
assert column(P) == (p, a2*a3.bar()*v0[0], a3.bar()*v0[1])
assert column(P0) == (p, c2*c1.bar()*v0[0], c1.bar()*v0[1])
assert Q[0][0] == q
assert u == (q.bar(), d, -d * q0 * c1.bar())
I = [[one if i == j else zero for j in range(3)] for i in range(3)]
assert product(P, connector(a3,a2,a1)) == I
assert product(Q,Qinverse) == I
w = q.bar() - p

g = one - q.norm()
n = (zero, s*u[2].bar(), -u[1].bar())
eta = s*d*q0*c1.bar()*(d+r.bar())
assert g == d*d*(one+delta)
assert pairing(n,n) == s*g
assert pairing(n,u) == zero
assert one-p.norm()-q.norm() == d*d*delta*(d+r).norm()
assert eta.norm() == s*(one-p.norm()-q.norm())

axis = (one,-d,-q0*phase.bar())
b = w.bar()
assert pairing(u,axis) == b
assert pairing(n,axis) == eta
assert g*axis[1] == d*(b-q-eta*q0.bar()*c1)
assert s*g*axis[2] == s*(b-q)*u[2] + eta*n[2]
G = reflection(axis)
assert G == product(product(T(phase),S),T(phase))
assert column(product(product(T(phase),G),Qinverse)) == column(P0)
print("Verified the unit axis and both connector projections for all six symbolic exponents.")
