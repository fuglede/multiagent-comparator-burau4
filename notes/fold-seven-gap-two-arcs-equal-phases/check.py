"""Exact Laurent controls for the three equal-phase connector splits."""

from collections import Counter


def add(*polynomials):
    result = Counter()
    for polynomial in polynomials:
        result.update(polynomial)
    return {degree: c for degree, c in result.items() if c}


def scale(polynomial, scalar):
    return {degree: c*scalar for degree, c in polynomial.items() if c*scalar}


def multiply(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            result[i+j] += a*b
    return {degree: c for degree, c in result.items() if c}


def bar(polynomial):
    return {-degree: c for degree, c in polynomial.items()}


def shift(polynomial, power):
    return {degree+power: c for degree, c in polynomial.items()}


def product_matrix(left, right):
    return [[add(*(multiply(a, b) for a, b in zip(row, column)))
             for column in zip(*right)] for row in left]


ONE = {0: 1}
s = {-1: -1, 1: -1}
p = add(s, {0: -1})
p_plus_two = add(p, {0: 2})
q = {0: 1, 1: 1}
p2 = multiply(p, p)
delta = add(ONE, scale(p2, -1))
f = dict.fromkeys(range(-2, 3), 1)
h = dict.fromkeys(range(-3, 4), 1)
T = [[ONE, {}, {}], [{}, p, multiply(s, bar(q))], [{}, q, scale(p, -1)]]
S = [[{}, ONE, {}], [ONE, {}, {}], [{}, {}, ONE]]
B = product_matrix(T, S)
B_inverse = product_matrix(S, T)


def norm(poly):
    return multiply(poly, bar(poly))


def column(matrix):
    return tuple(row[0] for row in matrix)


def apply(matrix, vector):
    return tuple(add(*(multiply(term, coordinate) for term, coordinate in zip(row, vector))) for row in matrix)


def inner(a, b):
    return add(*(multiply(multiply(bar(x), y), g) for x, y, g in zip(a, b, (ONE, ONE, s))))


def reflection(axis):
    assert inner(axis, axis) == {0: 2}
    return [[add(ONE if i == j else {}, scale(multiply(multiply(axis[i], bar(axis[j])), g), -1))
             for j, g in enumerate((ONE, ONE, s))] for i in range(3)]


def power_axis(turn, exponent):
    axis = (ONE, {0: -1}, {})
    for _ in range(exponent):
        axis = apply(turn, axis)
    return axis


def unit_factor(dividend, divisor):
    first = min(dividend)
    second = min(divisor)
    degree = first - second
    sign = 1 if dividend[first] == divisor[second] else -1
    assert dividend == scale(shift(divisor, degree), sign)
    return degree, sign


def connector(length):
    result = S
    for _ in range(length):
        result = product_matrix(result, B)
    return result


def main():
    nilpotent = [[add({0: sum(entry.values())}, {0: -int(i == j)})
                  for j, entry in enumerate(row)] for i, row in enumerate(B)]
    squared = product_matrix(nilpotent, nilpotent)
    assert nilpotent[1][0] == {0: -3} and squared[1][0] == {0: -2}
    assert not any(entry for row in product_matrix(nilpotent, squared) for entry in row)
    assert delta == multiply(s, norm(q))
    assert f == add(p2, p, {0: -1})
    assert h == add(ONE, p, scale(p2, -2), scale(multiply(p, p2), -1))
    assert inner(({}, s, q), ({}, s, q)) == scale(s, 2)
    rows = (
        (2, multiply(p, f), (delta, p, scale(multiply(p, q), -1)),
         h, ONE, multiply(multiply(s, s), multiply(p, q))),
        (4, p, (multiply(multiply(p, p_plus_two), delta), multiply(p, f), multiply(q, add(h, scale(p, -1)))),
         multiply(p, h), p, multiply(s, multiply(q, f))),
        (5, {}, (scale(multiply(f, h), -1), multiply(multiply(p, p_plus_two), delta),
                multiply(multiply(p, p_plus_two), multiply(q, f))),
         scale(multiply(f, h), -1), f, multiply(s, multiply(multiply(p, p_plus_two), q))),
    )
    q5_plus_one = add({0: 2}, multiply(multiply(p2, add(p, {0: -1})), multiply(p_plus_two, p_plus_two)))
    assert add(connector(5)[0][0], ONE) == q5_plus_one
    for q_length, p11, u, overlap, first_factor, eta0 in rows:
        p_length = 5-q_length
        P, Q = connector(p_length), connector(q_length)
        assert (P[0][0], column(Q)) == (p11, u)
        q11 = u[0]
        assert overlap == add(q11, scale(p11, -1))
        gram = add(ONE, scale(norm(q11), -1))
        n = ({}, multiply(s, bar(u[2])), scale(bar(u[1]), -1))
        assert not inner(u, n) and inner(n, n) == multiply(s, gram)
        eta_norm = multiply(s, add({0: 2}, scale(norm(first_factor), -1),
                                   scale(norm(h), -1), scale(multiply(p11, q11), -2)))
        assert eta_norm == norm(eta0)
        for arc_odd, first, baseline in (
            (True, first_factor, product_matrix(product_matrix(T, P), Q)),
            (False, h, product_matrix(product_matrix(P, T), Q)),
        ):
            shift_count = (q_length-p_length-1)//2 if arc_odd else 3
            chosen_turn = B_inverse if shift_count >= 0 else B
            axis = power_axis(chosen_turn, abs(shift_count))
            assert reflection(axis) == baseline
            degree, sign = unit_factor(axis[0], first)
            axis = tuple(scale(shift(coordinate, -degree), sign) for coordinate in axis)
            assert axis[0] == first
            b = apply(Q, axis)[0]
            assert multiply(first, bar(b)) == overlap
            eta = inner(n, axis)
            assert norm(eta) == eta_norm
            eta_degree, eta_sign = unit_factor(eta, eta0)
            second_rhs = add(multiply(add(b, scale(multiply(q11, first), -1)), u[1]),
                             multiply(eta, bar(u[2])))
            assert multiply(gram, axis[1]) == second_rhs
            print(f'{p_length}/{q_length} H parity {int(arc_odd)}, eta/eta0 = {eta_sign} z^{eta_degree}')


if __name__ == '__main__':
    main()
