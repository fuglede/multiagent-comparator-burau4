"""Check the logarithmic derivative obstruction for five T occurrences."""

from collections import Counter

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


def exponent_modes():
    """Write the template as a Laurent matrix in x and the five x^m variables."""
    projectors = {
        slope: tuple(tuple(one if i == j == k else zero for j in range(3)) for i in range(3))
        for k, slope in enumerate((-1, 1, 0))
    }
    modes = {(): identity}
    for i in range(5):
        gap_end = swap if i < 4 else identity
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


def adjoint_odd_jet(modes, entry, order, parameters):
    # These coordinates of J are both one. The odd derivative of x -> x^-1 changes sign.
    assert 2 not in entry and order % 2 == 1
    return polynomial_sum(logarithmic_derivative(modes, pair, order, parameters)
                          for pair in (entry, tuple(reversed(entry))))


def verify():
    modes = exponent_modes()
    variables = tuple({(i,): 1} for i in range(5))
    first_diagonal = adjoint_odd_jet(modes, (0, 0), 1, variables)
    first_offdiagonal = adjoint_odd_jet(modes, (0, 1), 1, variables)
    assert first_diagonal == {(0,): 30, (1,): 18, (2,): -18, (3,): -30, (4,): 30}
    assert first_offdiagonal == {(0,): 48, (1,): 24, (2,): -24, (3,): -48}
    restricted = ({(3,): 1, (4,): 5}, {(2,): 1, (4,): -10}, *variables[2:])
    third_diagonal = adjoint_odd_jet(modes, (0, 0), 3, restricted)
    assert third_diagonal == {(4,): 720, (4, 4, 4): -63360}
    print("Verified the five-occurrence linear constraints and cubic certificate.")


if __name__ == "__main__":
    verify()
