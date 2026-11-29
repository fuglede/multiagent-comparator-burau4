"""Short exact replays of the cyclic trace repair."""

from functools import cache
from pathlib import Path
from runpy import run_path

planes = run_path(str(Path(__file__).with_name('exterior-leading-planes.py')))
core, E = planes['core'], planes['E']
H, J, M, product = (planes[name] for name in ('H', 'J', 'M', 'product'))
mat, monomial, coefficient = (core[name] for name in ('mat', 'monomial', 'coefficient'))
shift = core['mixed']['base']['shift']
add = core['g']['add']


@cache
def interval(m):
    return product(E, M, M, M, J, *([M]*(3*m)), J)


def check_coefficients():
    basis = mat((1, monomial(2), 0), (0, 1, monomial(1, -1)), (0, 1, 1))
    diagonal = mat((monomial(-1, -1), 0, 0), (0, 1, 0), (0, 0, monomial(1, -1)))
    assert product(H, basis) == product(basis, diagonal)
    for m in (0, 1, 6, 7):
        normalized = shift(interval(m), 3*m+12)
        assert coefficient(normalized, 0) == ((6-m, 1, 0), (-1, 0, 0), (0, 0, 0))
        if m == 6:
            assert coefficient(normalized, 1)[0][0] == 34


def lower_option(left, right):
    if left[0] == right[0]:
        return left[0], left[1]+right[1]
    return min(left, right)


def extend(value, term):
    return value[0]+term[0], value[1]*term[1]


def path_minimum(monomers, edges):
    if not monomers:
        return 0, 1
    previous, last = (0, 1), monomers[0]
    for monomer, edge in zip(monomers[1:], edges):
        previous, last = last, lower_option(extend(last, monomer), extend(previous, edge))
    return last


def cyclic_prediction(factors):
    monomers = [(1, 34) if m == 6 else (0, 6-m) for h, m in factors]
    edges = [(h, (-1)**(h+1)) for h, m in factors]
    if len(factors) == 1:
        return monomers[0]
    ordinary = path_minimum(monomers, edges[:-1])
    with_closing = extend(path_minimum(monomers[1:-1], edges[1:-2]), edges[-1])
    return lower_option(ordinary, with_closing)


def check_product(factors):
    matrices = [product(*([H]*h), interval(m)) for h, m in factors]
    matrix = product(*matrices[::-1])
    trace = add(*(matrix[i][i] for i in range(3)))
    shift_total = sum(h+3*m+12 for h, m in factors)
    expected_order, expected_coefficient = cyclic_prediction(factors)
    assert expected_order < shift_total and expected_coefficient
    assert min(trace) == expected_order-shift_total
    assert trace[min(trace)]*(-1)**sum(h for h, m in factors) == expected_coefficient


if __name__ == '__main__':
    check_coefficients()
    for example in (((1, 6),), ((1, 6), (1, 6)), ((2, 6), (2, 6)),
                    ((1, 6), (1, 7)), ((1, 6), (1, 6), (1, 6)), ((1, 6),)*4,
                    ((1, 6), (2, 6), (1, 7), (3, 6), (1, 6)),
                    ((3, 6), (4, 6), (1, 5), (2, 6))):
        check_product(example)
    print('Checked the H eigenbasis, the recovered coefficient, and cyclic trace minima.')
