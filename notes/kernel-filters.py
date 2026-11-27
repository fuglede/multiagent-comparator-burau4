"""Replay twist orders at the eight roots of unity from the kernel-filters notes."""

from functools import lru_cache, reduce
from itertools import zip_longest
from math import lcm


def trim(coefficients):
    coefficients = list(coefficients)
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return tuple(coefficients)


def divide_monic(dividend, divisor):
    dividend = list(dividend)
    quotient = [0] * max(0, len(dividend) - len(divisor) + 1)
    while len(dividend) >= len(divisor):
        power = len(dividend) - len(divisor)
        leading = dividend[-1]
        quotient[power] = leading
        for i, coeff in enumerate(divisor):
            dividend[power + i] -= leading * coeff
        dividend = list(trim(dividend))
    return trim(quotient), tuple(dividend)


@lru_cache(None)
def cyclotomic(order):
    polynomial = (-1,) + (0,) * (order - 1) + (1,)
    for divisor in range(1, order):
        if order % divisor == 0:
            polynomial, remainder = divide_monic(polynomial, cyclotomic(divisor))
            assert not remainder
    return polynomial


def add(left, right):
    return trim(a + b for a, b in zip_longest(left, right, fillvalue=0))


def product(left, right):
    result = [0] * max(0, len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return trim(result)


ZERO, ONE, Q, NEG_Q = (), (1,), (0, 1), (0, -1)
A = ((Q, ONE, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE))
B = ((ONE, ZERO, ZERO), (NEG_Q, Q, ONE), (ZERO, ZERO, ONE))
C = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, NEG_Q, Q))
A_THREE = tuple(row[:2] for row in A[:2])
B_THREE = tuple(row[:2] for row in B[:2])
EXPECTED = {
    5: (10, 10, 5, 5, 5),
    6: (3, None, 3, 1, 3),
    7: (14, 14, 7, 7, 7),
    8: (8, 8, 2, 4, 4),
    9: (18, 6, 9, 3, 9),
    10: (5, 5, 5, 5, 5),
    12: (12, 4, 3, 2, 6),
    18: (9, 3, 9, 3, 9),
}


def identity(size):
    return tuple(tuple(ONE if i == j else ZERO for j in range(size)) for i in range(size))


def check(root_order, expected):
    modulus = cyclotomic(root_order)

    def matmul(left, right):
        return tuple(tuple(
            divide_monic(reduce(add, map(product, row, column), ZERO), modulus)[1]
            for column in zip(*right)
        ) for row in left)

    def power(matrix, exponent):
        return reduce(matmul, (matrix,) * exponent, identity(len(matrix)))

    def matrix_order(matrix):
        unit = identity(len(matrix))
        current = unit
        for k in range(1, 2 * root_order + 1):
            current = matmul(current, matrix)
            if current == unit:
                return k
        return None

    three_twist = power(matmul(A, B), 3)
    four_twist = power(matmul(matmul(A, B), C), 4)
    folded_four_twist = power(matmul(matmul(A_THREE, B_THREE), A_THREE), 4)
    assert all(matrix_order(matrix) == root_order for matrix in (A, B, C))
    t_order = matrix_order(((NEG_Q,),))
    three_twist_order = matrix_order(three_twist)
    four_twist_order = matrix_order(four_twist)
    folded_four_twist_order = matrix_order(folded_four_twist)
    generic_exponent = lcm(four_twist_order, folded_four_twist_order)
    actual = (t_order, three_twist_order, four_twist_order,
              folded_four_twist_order, generic_exponent)
    assert actual == expected, (root_order, actual, expected)
    if root_order == 6:
        difference = tuple(tuple(
            add(entry, tuple(-coefficient for coefficient in diagonal))
            for entry, diagonal in zip(row, identity_row)
        ) for row, identity_row in zip(three_twist, identity(3)))
        assert any(entry for row in difference for entry in row)
        assert not any(entry for row in matmul(difference, difference) for entry in row)
    print(root_order, *actual)


if __name__ == '__main__':
    print('d, ord(t), ord(tau3), ord(tau4), ord(fold(tau4)), generic exponent')
    for order, expected in EXPECTED.items():
        check(order, expected)
