"""Check the two-mode trace calculation for odd weights and even positive turns."""

from math import inf
from pathlib import Path
from runpy import run_path

matching = run_path(str(Path(__file__).with_name('exterior-trace-matchings.py')))
H, J, M, product, shift = (matching[name] for name in ('H', 'J', 'M', 'product', 'shift'))
mat, monomial, coefficient, add = (
    matching[name] for name in ('mat', 'monomial', 'coefficient', 'add'))
lower_option, extend = matching['lower_option'], matching['extend']
planes = matching['planes']
Q, K = planes['Q'], planes['K']
valuation = planes['valuation']
multiply = planes['core']['g']['mul']
basis = mat((1, monomial(2), 0), (0, 1, monomial(1, -1)), (0, 1, 1))
inverse_numerator = mat(({0: 1, 1: 1}, monomial(2, -1), monomial(3, -1)),
                        (0, 1, monomial(1)), (0, -1, 1))


def check_jets():
    positive = product(inverse_numerator, shift(Q, 2), basis)
    assert positive == mat((-1, {1: 1, 3: 1}, monomial(3)),
                           (monomial(1, -1), {2: 1, 3: -1}, monomial(3, -1)),
                           (monomial(3), {3: 1, 5: 1}, monomial(4, -1)))
    for i in (1, 2):
        for j in (1, 2):
            residual = add(
                positive[i][j],
                multiply(positive[i][0], positive[0][j]),
            )
            assert all(degree >= 3 for degree in residual)
    step = product(inverse_numerator, shift(M, 1), basis)
    assert coefficient(step, 0) == ((-1, -1, 0), (1, 0, 0), (0, 0, 0))
    assert coefficient(step, 1) == ((0, 0, 1), (0, -1, 0), (1, 0, 0))
    for m in (0, 1, 3):
        squares = 3*m+2
        numerator = product(inverse_numerator, shift(product(*([M]*squares)), squares), basis)
        assert coefficient(numerator, 0) == ((0, 1, 0), (-1, -1, 0), (0, 0, 0))
        assert coefficient(numerator, 1)[0][0] == m
        if m == 0:
            assert not numerator[0][0]


def pair_multiply(left, right):
    return tuple(tuple(lower_option(extend(row[0], col[0]), extend(row[1], col[1]))
                       for col in zip(*right)) for row in left)


def pair_prediction(factors):
    unreachable = (inf, 0)
    value = (((0, 1), unreachable), (unreachable, (0, 1)))
    for kind, weight, m in factors:
        run = (((1, m) if m else unreachable, (0, 1)), ((0, -1), (0, -1)))
        sign = (-1)**weight
        if kind == 'weight':
            sep = (((0, 1), unreachable), (unreachable, (weight, sign)))
        else:
            sep = (((0, 1), (1, -1)), ((weight+1, sign), (weight+2, -sign)))
        value = pair_multiply(sep, pair_multiply(run, value))
    return lower_option(value[0][0], value[1][1])


def direct_trace(factors):
    matrices = []
    total_scale, sign_power = 0, 0
    for kind, weight, squares in factors:
        positive = kind == 'positive'
        turns = [Q] if positive else []
        matrices.append(product(*([H]*weight), *turns, *([M]*squares)))
        total_scale += weight+squares+2*positive
        sign_power += weight+positive
    matrix = product(*matrices[::-1])
    trace = add(*(matrix[i][i] for i in range(3)))
    return trace, total_scale, sign_power


def check_product(factors):
    trace, total_scale, sign_power = direct_trace(
        [(kind, weight, 3*m+2) for kind, weight, m in factors])
    order, lead = pair_prediction(factors)
    assert order < total_scale and lead > 0
    assert min(trace) == order-total_scale
    assert trace[min(trace)]*(-1)**sign_power == lead


def scalar_delay(previous, current):
    previous_kind, previous_weight, _ = previous
    current_kind, _, squares = current
    if squares % 3 != 2:
        return 0
    if squares > 2 or current_kind == 'positive':
        return 1
    if previous_kind == 'positive':
        return previous_weight+1
    return inf


def check_separated_defects(factors):
    delays = [scalar_delay(factors[i-1], current) for i, current in enumerate(factors)]
    for i, (kind, weight, squares) in enumerate(factors):
        defect = weight+3 if kind == 'positive' else weight
        assert defect > delays[i]+delays[(i+1) % len(factors)]
    trace, total_scale, _ = direct_trace(factors)
    assert min(trace) == sum(delays)-total_scale < 0


def check_unit_blocks():
    bounds = ((0, 1, 2), (1, 2, 2), (2, 3, 3))
    for m in (0, 1, 4):
        squares = 3*m+2
        block = product(*([M]*squares), K)
        numerator = product(inverse_numerator, shift(block, squares+1), basis)
        assert all(valuation(entry) >= bound
                   for row, row_bounds in zip(numerator, bounds)
                   for entry, bound in zip(row, row_bounds))
        assert numerator[0][0][0] == -1 and numerator[0][1][1] == 1
        assert numerator[1][0][1] == -m-1 and numerator[1][1][2] == m+1
    single = product(M, M, K, M, M)
    trace = add(*(single[i][i] for i in range(3)))
    assert min(trace) == -4 and trace[-4] == -2
    mixed = product(M, M, K, M, M, H, M, M, H, H, Q, M, M)
    trace = add(*(mixed[i][i] for i in range(3)))
    assert min(trace) < 0


def check_odd_positive_blocks():
    for m, b, c in ((0, 2, 0), (0, 4, 2), (1, 2, 1), (3, 4, 3)):
        squares = 3*m+2
        block = product(*([H]*c), *([M]*squares), *([H]*b), K)
        numerator = product(inverse_numerator, shift(block, c+squares+b+1), basis)
        k = 1 if m else b
        bounds = ((k, k+1, k+2), (c, c+1, c+3), (2*c+1, 2*c+2, 2*c+4))
        assert all(valuation(entry) >= bound
                   for row, row_bounds in zip(numerator, bounds)
                   for entry, bound in zip(row, row_bounds))
        assert numerator[0][0][k] == -(m or 1) and numerator[0][1][k+1] == (m or 1)
        assert numerator[1][0][c] == -1 and numerator[1][1][c+1] == 1
    example = product(H, *([M]*5), H, H, K, *([M]*8))
    trace = add(*(example[i][i] for i in range(3)))
    assert min(trace) < 0


def check_paired_negative_units():
    squares_of_unit = shift(product(J, J), 1)
    top_covector = (inverse_numerator[0],)
    assert product(top_covector, squares_of_unit) == top_covector
    for multipliers, r in (((0,), 0), ((2,), 0), ((0, 0, 0), 0), ((1, 3), 2)):
        pairs = [product(J, *([M]*(3*m)), J) for m in multipliers]
        units = product(*pairs)
        unit_weight = sum(3*m+1 for m in multipliers)
        unit_num = product(inverse_numerator, shift(units, unit_weight), basis)
        assert coefficient(unit_num, 2)[0][1] == sum(multipliers)
        squares = 3*r+2
        weight = squares+unit_weight
        block = product(units, *([M]*squares))
        numerator = product(inverse_numerator, shift(block, weight), basis)
        total = sum(multipliers)
        assert coefficient(numerator, 0) == ((0, 1, 0), (-1, -total-1, 0), (1, total+1, 0))
        assert coefficient(numerator, 1)[0][0] == r
        if r == 0:
            assert coefficient(numerator, 2)[0][0] == -total
            if total == 0:
                assert not numerator[0][0]
    example = product(H, H, Q, J, *([M]*6), J, *([M]*5))
    trace = add(*(example[i][i] for i in range(3)))
    assert min(trace) < 0
    separated = product(H, Q, M, *([H]*5), J, M, M, M, J, M, M)
    trace = add(*(separated[i][i] for i in range(3)))
    assert min(trace) == -13


if __name__ == '__main__':
    check_jets()
    for word in ((('weight', 1, 0),), (('positive', 0, 0),),
                 (('positive', 2, 0), ('weight', 1, 0), ('positive', 4, 0)),
                 (('positive', 2, 2), ('weight', 3, 0), ('weight', 5, 0)),
                 (('weight', 3, 1), ('positive', 0, 0), ('weight', 1, 0), ('weight', 7, 1))):
        check_product(word)
    check_separated_defects((('positive', 2, 1), ('weight', 6, 2), ('positive', 1, 3)))
    check_separated_defects((('weight', 3, 5), ('weight', 4, 5), ('positive', 1, 2)))
    check_separated_defects((('positive', 0, 2), ('weight', 3, 2)))
    check_unit_blocks()
    check_odd_positive_blocks()
    check_paired_negative_units()
    print('Checked the mode costs and the trace pole for mixed square-run products.')
