"""Check the infinity coefficients, trace matches and isolated-rise transfers."""

from pathlib import Path
from runpy import run_path

odd = run_path(str(Path(__file__).with_name('exterior-odd-unit-trace.py')))
add, mat, monomial, product, shift, scale, sign = (
    odd[name] for name in ('add', 'mat', 'monomial', 'product', 'shift', 'scale', 'sign'))
basis, inverse_numerator, raw_interval = (
    odd[name] for name in ('basis', 'inverse_numerator', 'raw_interval'))
path_minimum, lower_option, extend = (
    odd[name] for name in ('path_minimum', 'lower_option', 'extend'))


def infinity_interval(a, k):
    numerator = product(inverse_numerator, raw_interval(a, k), basis)
    reciprocal = tuple(tuple({-d: c for d, c in entry.items()} for entry in row)
                       for row in numerator)
    return scale(reciprocal, monomial(2*k+2, sign(a+1)))


def check_coefficients():
    for a in (-1, 0, 2, 5):
        for k in (0, 1, 2, 4):
            raw = infinity_interval(a, k)
            assert raw[2] == ({1-a+3*k: -1, 2-a+3*k: -1}, {}, {})
            assert not raw[0][0] and not raw[1][0]
            xi, xi_prime = ({d-a: -c for d, c in entry.items()} for entry in raw[0][1:])
            eta, eta_prime = ({d: sign(a)*c for d, c in entry.items()} for entry in raw[1][1:])
            for value in (xi, xi_prime, eta, eta_prime):
                assert min(value) == 0 and value[0] == 1 and 1 not in value
            expected_xi_difference = {3+3*k: 1, 4+3*k: 1}
            expected_eta_difference = {2+3*k: -1, 3+3*k: -1}
            assert add(xi_prime, {d: -c for d, c in xi.items()}) == expected_xi_difference
            assert add(eta_prime, {d: -c for d, c in eta.items()}) == expected_eta_difference


def matching_at_infinity(factors):
    if len(factors) == 1:
        minimum, coefficient = 0, 1
    else:
        monomers = [(0, 1)]*len(factors)
        edges = [(1+a-b+3*k, sign(a+b))
                 for (a, _), (b, k) in zip(factors, factors[1:]+factors[:1])]
        ordinary = path_minimum(monomers, edges[:-1])
        closing = extend(path_minimum(monomers[1:-1], edges[1:-2]), edges[-1])
        minimum, coefficient = lower_option(ordinary, closing)
    return sum(2*k+1 for _, k in factors)-minimum, sign(len(factors))*coefficient


def check_trace(factors):
    matrix = product(*(raw_interval(a, k) for a, k in reversed(factors)))
    trace = add(*(matrix[i][i] for i in range(3)))
    degree, coefficient = matching_at_infinity(factors)
    assert max(trace) <= degree and trace.get(degree, 0) == coefficient
    if coefficient:
        assert degree == max(trace) and degree > 0


def check_groups(groups):
    previous = groups[-1][-1][0]
    leader_matrices = []
    extracted_order = 0
    for group in groups:
        a, k = group[0]
        delta = 1+previous-a+3*k
        assert delta > 0
        final = group[-1][0]
        if len(group) == 1:
            delay = 0
            expected = ((0, 0, 0), (-int(delta == 1), sign(a), 0), (0, 0, 0))
        else:
            assert len(group) == 2 and 1+a-final+3*group[-1][1] == 0
            delay = int(sign(a) != sign(final) and delta >= 2)
            if delay:
                expected = ((0, -sign(a), 0), (-sign(final)*int(delta == 2), 1, int(k == 0)),
                            (0, 1, 0))
            else:
                expected = ((0, 0, 0), (-sign(final)*int(delta == 1), 1+sign(a+final), 0),
                            (0, 0, 0))
        frame = mat((monomial(-final), 0, 0), (0, monomial(-1), monomial(-1)), (0, 0, 1))
        inverse = mat((monomial(previous), 0, 0), (0, monomial(1), -1), (0, 0, 1))
        matrix = product(*(infinity_interval(*interval) for interval in reversed(group)))
        weighted = product(frame, shift(matrix, -delay), inverse)
        assert all(d >= 0 for row in weighted for entry in row for d in entry)
        assert tuple(tuple(entry.get(0, 0) for entry in row) for row in weighted) == expected
        leader_matrices.append(mat(*expected))
        extracted_order += sum(2*length+1 for _, length in group)-delay
        previous = final
    assert extracted_order > 0
    return product(*reversed(leader_matrices))


def check_alternating(b, pairs):
    groups = []
    for k_low, k_high in pairs:
        pair = ((b, k_low), (b+1, k_high))
        groups.extend(((pair[0],), (pair[1],)) if k_high else (pair,))
    assert check_groups(groups)[1][1] in (monomial(0, 1), monomial(0, -1))


if __name__ == '__main__':
    check_coefficients()
    for factors in (((-1, 0),), ((5, 0), (1, 2), (4, 0)), ((0, 0), (1, 0)),
                    ((11, 0), (8, 1), (3, 0), (0, 1))):
        check_trace(factors)
    for b in (-1, 0, 3):
        check_alternating(b, ((0, 0),))
        check_alternating(b, ((1, 0), (0, 2), (3, 0), (0, 1), (1, 0)))
        check_alternating(b, ((0, 1), (1, 0), (0, 0))*3)
    assert check_groups((((0, 0), (4, 1)), ((4, 0),)))[1][1]
    assert not any(check_groups((((0, 0), (1, 0)), ((1, 0),))*2)[1])
    print('Checked the infinity coefficients, trace degree and all leading action types.')
