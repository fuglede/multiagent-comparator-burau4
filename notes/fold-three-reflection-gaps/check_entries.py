"""Check the symbolic matrix-entry elimination for three crossings."""

from collections import Counter
from itertools import product


def add(*polynomials):
    result = Counter()
    for polynomial in polynomials:
        result.update(polynomial)
    return {key: value for key, value in result.items() if value}


def scale(scalar, polynomial):
    return {key: scalar * value for key, value in polynomial.items() if scalar * value}


def multiply(*polynomials):
    result = {(): 1}
    for polynomial in polynomials:
        next_result = Counter()
        for left, a in result.items():
            for right, b in polynomial.items():
                next_result[tuple(sorted(left + right))] += a * b
        result = add(next_result)
    return result


def conjugate(polynomial):
    return {tuple(sorted(name if name == "s" else name.swapcase() for name in monomial)): coefficient
            for monomial, coefficient in polynomial.items()}


def symbol(name):
    return {(name,): 1}


def product_matrix(left, right):
    return tuple(tuple(add(*(multiply(x, y) for x, y in zip(row, column))) for column in zip(*right))
                 for row in left)


def verify_gauge():
    # Rows encode twice v_i as combinations of the three line exponents.
    doubled = ((1, -1, 1), (1, 1, -1), (-1, 1, 1))
    for i in range(3):
        assert tuple(a + b for a, b in zip(doubled[i], doubled[(i + 1) % 3])) == tuple(
            2 * (i == column) for column in range(3))


def verify_entries():
    zero, one = {}, {(): 1}
    first, second, third = 0, 1, 2
    s = symbol("s")
    c = tuple(symbol(f"c{i}") for i in range(3))
    d = tuple(symbol(f"d{i}") for i in range(3))
    cbar, dbar = tuple(map(conjugate, c)), tuple(map(conjugate, d))
    for delta1, delta2 in product((-1, 1), repeat=2):
        delta = (delta1, delta2, delta1 * delta2)
        # A plane block followed by S, with first coordinate character one.
        factors = [
            ((zero, one, zero),
             (d[i], zero, scale(-delta[i], multiply(s, cbar[i]))),
             (c[i], zero, scale(delta[i], dbar[i])))
            for i in range(3)
        ]
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            cyclic = product_matrix(product_matrix(factors[i], factors[j]), factors[k])
            assert cyclic[first][first] == scale(-delta[j], multiply(s, cbar[j], c[k]))

        g = product_matrix(product_matrix(factors[0], factors[1]), factors[2])
        rotated = product_matrix(product_matrix(factors[1], factors[2]), factors[0])
        relation12 = add(rotated[first][second], scale(-1, conjugate(rotated[second][first])))
        factor = add(one, scale(delta[0], multiply(s, c[1], cbar[0])))
        assert relation12 == add(multiply(d[2], factor), scale(-1, multiply(dbar[0], dbar[1])))

        relation13 = add(conjugate(g[first][third]), scale(-1, multiply(s, g[third][first])))
        divided = add(scale(-delta[0], multiply(c[1], d[2])),
                      scale(-1, multiply(c[0], d[2])),
                      scale(-delta[2], multiply(dbar[0], dbar[1], c[2])))
        assert relation13 == multiply(s, divided)

        cubic = add(c[0], scale(delta[0], c[1]), scale(delta[2], c[2]),
                    scale(delta[0] * delta[2], multiply(s, c[1], cbar[0], c[2])))
        assert add(divided, scale(-delta[2], multiply(c[2], relation12))) == scale(
            -1, multiply(d[2], cubic))


if __name__ == "__main__":
    verify_gauge()
    verify_entries()
    print("Verified the gauge and the symbolic elimination for all four plane determinant patterns.")
