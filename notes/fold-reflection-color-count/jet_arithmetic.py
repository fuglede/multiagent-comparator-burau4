"""Exact self-adjoint logarithmic jets at t=-exp(u)."""

from fractions import Fraction
from math import comb


class Polynomial:
    def __init__(self, terms=0):
        self.terms = ({index: c for index, c in terms.items() if c}
                      if isinstance(terms, dict) else ({(): terms} if terms else {}))

    def __add__(self, other):
        other = other if isinstance(other, Polynomial) else Polynomial(other)
        terms = self.terms.copy()
        for index, c in other.terms.items():
            terms[index] = terms.get(index, 0) + c
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({index: -c for index, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = other if isinstance(other, Polynomial) else Polynomial(other)
        terms = {}
        for i, a in self.terms.items():
            for j, b in other.terms.items():
                index = tuple(sorted(i + j))
                terms[index] = terms.get(index, 0) + a*b
        return Polynomial(terms)

    __rmul__ = __mul__

    def __pow__(self, n):
        result = Polynomial(1)
        for _ in range(n):
            result *= self
        return result

    def __bool__(self):
        return bool(self.terms)

    def __str__(self):
        return ' + '.join(f'{c}{"*" if index else ""}{"*".join(f"m{i}" for i in index)}'
                          for index, c in sorted(self.terms.items(), key=lambda item: (len(item[0]), item[0])))


def identity():
    return tuple(tuple(Polynomial(int(i == j)) for j in range(3)) for i in range(3))


def zero():
    return tuple(tuple(Polynomial() for _ in range(3)) for _ in range(3))


def product_matrix(x, y):
    return tuple(tuple(sum(x[i][k] * y[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def matrix_product(x, y):
    matrices = []
    for n in range(len(x)):
        terms = tuple(product_matrix(x[k], y[n-k]) for k in range(n+1))
        matrices.append(tuple(tuple(sum(comb(n,k)*terms[k][i][j] for k in range(n+1))
                                    for j in range(3)) for i in range(3)))
    return tuple(matrices)


def deck(depth, m, odd):
    return tuple(((Polynomial() if odd else (-m)**k, (-m)**k if odd else Polynomial(), Polynomial()),
                  (m**k if odd else Polynomial(), Polynomial() if odd else m**k, Polynomial()),
                  (Polynomial(), Polynomial(), Polynomial(int(k == 0)))) for k in range(depth+1))


def edge(depth):
    result = []
    for k in range(depth+1):
        s = -(1 + (-1)**k)
        p = s - int(k == 0)
        q = 1 + int(k == 0)
        sqb = s - int(k == 0) - (-2)**k
        result.append(((int(k == 0), 0, 0), (0, p, sqb), (0, q, -p)))
    return tuple(result)


def reflecting_word(depth, pattern, parameters):
    T = edge(depth)
    G = (identity(),) + (zero(),)*depth
    for odd, m in zip(pattern, parameters):
        G = matrix_product(matrix_product(G, T), deck(depth, m, odd))
    return G


def self_adjoint_jets(G):
    depth = len(G) - 1
    J = tuple(((int(k == 0), 0, 0), (0, int(k == 0), 0), (0, 0, -(1 + (-1)**k))) for k in range(depth+1))
    JG = matrix_product(J, G)
    return tuple(tuple(tuple(JG[k][i][j] - ((-1)**k)*JG[k][j][i]
                            for j in range(3)) for i in range(3)) for k in range(depth+1))


def solve_linear(rows, variables):
    result = [list(map(Fraction, [f.terms.get((i,), 0) for i in range(variables)] +
                              [f.terms.get((), 0)])) for f in rows if f]
    pivots = []
    for i in range(variables):
        next_row = next((j for j in range(len(pivots), len(result)) if result[j][i]), None)
        if next_row is None:
            continue
        k = len(pivots)
        row = result[next_row]
        result[next_row] = result[k]
        result[k] = [c/row[i] for c in row]
        for j, original in enumerate(result):
            if j != k:
                result[j] = [c-original[i]*d for c,d in zip(original, result[k])]
        pivots.append(i)
    if any(any(row) for row in result[len(pivots):]):
        raise ValueError("inconsistent linear system")
    parametrization = [Polynomial({(i,):1}) for i in range(variables)]
    for i, row in zip(pivots,result):
        parametrization[i] = Polynomial({(j,):-row[j] for j in range(variables) if j not in pivots}
                                        | {():-row[-1]})
    return tuple(parametrization)
