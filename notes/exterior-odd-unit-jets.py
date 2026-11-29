"""Check first-order specialization and the four-interval detection argument."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path
from typing import NamedTuple

odd_runs = run_path(str(Path(__file__).with_name('exterior-odd-unit-trace.py')))
H, J, Q, mat, product, add, monomial, sign = (
    odd_runs[name] for name in ('H', 'J', 'Q', 'mat', 'product', 'add', 'monomial', 'sign'))
raw_interval = odd_runs['raw_interval']
matching_prediction = odd_runs['matching_prediction']


class Jet(NamedTuple):
    orientation: int
    height: int
    count: int
    scalar: int
    upper_height: int
    upper_count: int


def compose(outer, inner):
    area = outer.height*inner.count - outer.count*inner.height
    inner_weight = area - 2*outer.orientation*outer.scalar
    return Jet(
        outer.orientation*inner.orientation,
        outer.height + outer.orientation*inner.height,
        outer.count + outer.orientation*inner.count,
        outer.scalar + inner.scalar - outer.orientation*area,
        outer.upper_height + outer.orientation*inner.upper_height
        + inner_weight*inner.height + inner.scalar*outer.height,
        outer.upper_count + outer.orientation*inner.upper_count
        + inner_weight*inner.count + inner.scalar*outer.count,
    )


def interval_jet(a, k):
    if k % 2:
        return Jet(-1, a, 0, k+1, (k+1)*a, 3*(k//2))
    return Jet(1, a, 1, k+1-a, (k+1)*a, a-k//2)


def jet_matrices(jet):
    eps, h, d, scalar, upper_h, upper_d = jet
    x, y = h+3*d, -h-2*d
    upper_x, upper_y = upper_h+3*upper_d, -upper_h-2*upper_d
    constant = ((1, eps*x, eps*y), (0, eps, 0), (0, 0, eps))
    linear = (
        (-2*scalar, eps*upper_x, eps*upper_y),
        (2*y, eps*(scalar+y*x), eps*y*y),
        (-2*x, -eps*x*x, eps*(scalar-x*y)),
    )
    return constant, linear


def taylor_at_minus_one(matrix):
    return tuple(tuple(add(
        monomial(0, sum(coeff*sign(degree) for degree, coeff in entry.items())),
        monomial(1, sum(degree*coeff*sign(degree-1) for degree, coeff in entry.items())),
    ) for entry in row) for row in matrix)


def adapted_jet(matrix):
    basis = mat((-1, Fraction(-3, 2), 2),
                (1, Fraction(5, 2), -2),
                (1, Fraction(3, 2), -1))
    inverse_basis = mat((Fraction(-1, 2), Fraction(-3, 2), 2), (1, 1, 0), (1, 0, 1))

    def gauge(direction):
        return mat(
            (1, monomial(1, 6*direction), monomial(1, -4*direction)),
            (monomial(1, -2*direction), {0: 1, 1: Fraction(-5*direction, 2)}, 0),
            (monomial(1, -direction), 0, {0: 1, 1: Fraction(-5*direction, 2)}),
        )

    adjusted = product(gauge(-1), inverse_basis, taylor_at_minus_one(matrix), basis, gauge(1))
    return tuple(tuple(tuple(entry.get(degree, 0) for entry in row) for row in adjusted)
                 for degree in (0, 1))


def check_generators():
    assert adapted_jet(H) == jet_matrices(Jet(1, 1, 0, 0, 0, 0))
    assert adapted_jet(product(Q, J)) == jet_matrices(Jet(1, 0, 1, 1, 0, 0))
    assert adapted_jet(product(Q, J, J, J)) == jet_matrices(Jet(-1, 0, 0, 2, 0, 0))
    assert adapted_jet(product(J, J, J, J)) == jet_matrices(Jet(1, 0, 0, 2, 0, -3))
    for a, k in ((-1, 0), (-1, 1), (0, 0), (3, 2), (2, 3), (7, 4)):
        assert adapted_jet(raw_interval(a, k)) == jet_matrices(interval_jet(a, k))


def check_products():
    examples = (
        (((1, 0), (0, 1), (1, 0), (0, 1)), Jet(1, 0, 0, 4, -6, -6), (-6, 0)),
        (((11, 0), (8, 1), (3, 0), (0, 1)), Jet(1, 0, 0, 0, -48, 0), (-10, 0)),
        (((3, 0), (0, 1), (3, 0), (0, 1)), Jet(1, 0, 0, 0, 0, 0), (-10, 1)),
    )
    for factors, expected_jet, expected_matching in examples:
        word_jet = Jet(1, 0, 0, 0, 0, 0)
        for interval in factors:
            word_jet = compose(interval_jet(*interval), word_jet)
        assert word_jet == expected_jet
        word = product(*(raw_interval(a, k) for a, k in reversed(factors)))
        assert adapted_jet(word) == jet_matrices(word_jet)
        assert matching_prediction(factors) == expected_matching


if __name__ == '__main__':
    check_generators()
    check_products()
    print('Checked the composition of first-order jets and both cancellation cases.')
