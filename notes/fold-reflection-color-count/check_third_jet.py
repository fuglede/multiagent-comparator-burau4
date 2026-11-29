"""Check the logarithmic derivative obstruction for five or six T occurrences."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_first_jet import identity, multiply, one, swap, turn, zero


def polynomial_sum(polynomials):
    result = Counter()
    for polynomial in polynomials:
        result.update(polynomial)
    return {key: value for key, value in result.items() if value}


def monomial_product(left, right):
    result = Counter()
    for left_powers, a in left.items():
        for right_powers, b in right.items():
            result[tuple(sorted(left_powers + right_powers))] += a * b
    return {key: value for key, value in result.items() if value}


def exponent_modes(gaps):
    """Write the template as a Laurent matrix in x and the x^m variables."""
    projectors = {
        slope: tuple(tuple(one if i == j == k else zero for j in range(3)) for i in range(3))
        for k, slope in enumerate((-1, 1, 0))
    }
    modes = {(): identity}
    for odd in gaps:
        gap_end = swap if odd == "1" else identity
        next_modes = {}
        for slopes, matrix in modes.items():
            entering = multiply(matrix, turn)
            for slope, projector in projectors.items():
                term = multiply(multiply(entering, projector), gap_end)
                if any(any(row) for row in term):
                    next_modes[slopes + (slope,)] = term
        modes = next_modes
    return modes


def logarithmic_derivative(modes, entry, order, parameters):
    row, column = entry
    terms = []
    for slopes, matrix in modes.items():
        linear_part = polynomial_sum({key: slope*value for key, value in linear.items()}
                                     for slope, linear in zip(slopes, parameters))
        for degree, coefficient in matrix[row][column].items():
            shifted = linear_part | {(): degree}
            term = {(): coefficient}
            for _ in range(order):
                term = monomial_product(term, shifted)
            terms.append(term)
    return polynomial_sum(terms)


def adjoint_jet(modes, entry, order, parameters):
    # These coordinates of J are both one. Derivatives of x -> x^-1 contribute (-1)^order.
    assert 2 not in entry
    direct = logarithmic_derivative(modes, entry, order, parameters)
    transposed = logarithmic_derivative(modes, tuple(reversed(entry)), order, parameters)
    return polynomial_sum((direct, {key: -(-1)**order * value for key, value in transposed.items()}))


def verify_five():
    modes = exponent_modes("11110")
    variables = tuple({(i,): 1} for i in range(5))
    first_diagonal = adjoint_jet(modes, (0, 0), 1, variables)
    first_offdiagonal = adjoint_jet(modes, (0, 1), 1, variables)
    assert first_diagonal == {(0,): 30, (1,): 18, (2,): -18, (3,): -30, (4,): 30}
    assert first_offdiagonal == {(0,): 48, (1,): 24, (2,): -24, (3,): -48}
    restricted = ({(3,): 1, (4,): 5}, {(2,): 1, (4,): -10}, *variables[2:])
    third_diagonal = adjoint_jet(modes, (0, 0), 3, restricted)
    assert third_diagonal == {(4,): 720, (4, 4, 4): -63360}
    print("Verified the five-occurrence linear constraints and cubic certificate.")


def linear(*coefficients):
    return {(i,): coefficient for i, coefficient in enumerate(coefficients) if coefficient}


def verify_six():
    patterns = ("111000", "110100", "110010", "101010")
    rotations = [{pattern[i:] + pattern[:i] for i in range(6)} for pattern in patterns]
    assert sum(map(len, rotations)) == 20
    assert set().union(*rotations) == {"".join(bits) for bits in product("01", repeat=6)
                                      if bits.count("1") == 3}
    variables = tuple({(i,): 1} for i in range(6))

    def assert_jet(entry, order, parameters, expected):
        assert adjoint_jet(modes, entry, order, parameters) == expected

    modes = exponent_modes("111000")
    assert_jet((0, 1), 1, variables, linear(24, 0, -24, 0, 24))
    assert_jet((0, 0), 1, variables, linear(16, 0, -16, 16, 16, 16))
    restricted = (linear(0, 0, 1, 0, -1), variables[1], variables[2],
                  linear(0, 0, 0, 0, 0, -1), *variables[4:])
    assert_jet((0, 1), 2, restricted, {(4, 5): 288})

    modes = exponent_modes("110100")
    assert_jet((0, 0), 1, variables, linear(0, 0, 48))

    modes = exponent_modes("110010")
    assert_jet((0, 1), 1, variables, linear(24, 0, -24, 0, -24))
    assert_jet((0, 0), 1, variables, linear(16, 0, -16, 0, -16, 16))

    modes = exponent_modes("101010")
    assert_jet((1, 1), 1, variables, linear(0, -16, 0, -16, 0, -16))
    restricted = (variables[0], linear(0, 0, 0, -1, 0, -1), *variables[2:])
    assert_jet((0, 1), 2, restricted, {(0, 3): 48, (3, 4): -48, (2, 5): 48, (4, 5): -48})
    cubic = monomial_product({(3, 3): 1, (3, 5): 1}, linear(-864, 0, 0, 0, 864, -1296))
    assert_jet((0, 0), 3, restricted, cubic)
    restricted = (linear(0, 0, 0, 0, 1, Fraction(-3, 2)), restricted[1],
                  linear(0, 0, 0, Fraction(3, 2), 1), *variables[3:])
    assert_jet((0, 1), 3, restricted, {(3, 3, 5): 630, (3, 5, 5): 630})

    modes = exponent_modes("111110")
    assert_jet((0, 0), 1, variables, linear(48, 48, 0, -48, -48, 48))
    assert_jet((0, 1), 1, variables, linear(80, 64, 0, -64, -80))
    restricted = (linear(0, 0, 0, 0, 1, 4), linear(0, 0, 0, 1, 0, -5), *variables[2:])
    square_base = linear(0, 0, 1, -1, 0, Fraction(5, 2))
    squared = monomial_product(square_base, square_base)
    quadratic = polynomial_sum(({(): 2, (5, 5): Fraction(-125, 4)},
                                {key: -3*value for key, value in squared.items()}))
    assert_jet((0, 0), 3, restricted, monomial_product({(5,): 720}, quadratic))

    print("Verified all six-occurrence patterns through cyclic rotation and the selected jets.")


if __name__ == "__main__":
    verify_five()
    verify_six()
