"""Replay the matching and specialization tests for odd negative unit runs."""

from pathlib import Path
from runpy import run_path

parity = run_path(str(Path(__file__).with_name('exterior-parity-trace.py')))
H, J, K, Q, mat, product, shift = (
    parity[name] for name in ('H', 'J', 'K', 'Q', 'mat', 'product', 'shift'))
basis, inverse_numerator = parity['basis'], parity['inverse_numerator']
add, multiply, monomial = (parity[name] for name in ('add', 'multiply', 'monomial'))
path_minimum, lower_option, extend = (
    parity['matching'][name] for name in ('path_minimum', 'lower_option', 'extend'))
identity = mat((1, 0, 0), (0, 1, 0), (0, 0, 1))


def sign(exponent):
    return -1 if exponent % 2 else 1


def scale(matrix, polynomial):
    return tuple(tuple(multiply(entry, polynomial) for entry in row) for row in matrix)


def raw_interval(a, k):
    positive = (K,) if a == -1 else (H,)*a+(Q,)
    return product(*positive, *([J]*(2*k+1)))


def check_input_identities():
    first_block = mat(
        (0, {1: 1, 5: -1}, {2: -1, 5: -1}),
        (0, {2: 1, 5: 1}, {3: -1, 5: 1}),
        ({3: -1, 4: -1}, 0, 0),
    )
    computed = product(inverse_numerator, shift(product(Q, J), 3), basis)
    assert scale(computed, monomial(0, -1)) == first_block
    square_step = mat(
        (1, 0, 0),
        (0, {0: 1, 1: -1, 2: 1}, {1: -1, 2: 1}),
        (0, {0: -1, 1: 1, 2: -1, 3: 1}, {1: 1, 2: -1, 3: 1}),
    )
    computed = product(inverse_numerator, shift(product(J, J), 1), basis)
    assert computed == scale(square_step, {0: 1, 1: 1})

    gauge = mat((1, 0, 0), (0, 1, 0), (0, 0, monomial(1, -1)))
    inverse_gauge = mat((1, 0, 0), (0, 1, 0), (0, 0, monomial(-1, -1)))
    for a in (-1, 0, 1, 4):
        for k in (0, 1, 2, 4):
            shifted = shift(raw_interval(a, k), a+k+3)
            normalized = product(gauge, inverse_numerator, shifted, basis, inverse_gauge)
            expected = (
                (None, (1, 1), (1, 1)),
                (None, (a+2, sign(a)), (a+2, sign(a))),
                ((2*a+4, 1), None, None),
            )
            for row, bounds in zip(normalized, expected):
                for entry, bound in zip(row, bounds):
                    if bound is None:
                        assert not entry
                    else:
                        order = min(entry)
                        assert (order, sign(a+1)*entry[order]) == bound


def matching_prediction(factors):
    if len(factors) == 1:
        minimum, coefficient = 0, 1
    else:
        monomers = [(0, 1)]*len(factors)
        edges = [(b-a+1, sign(a+b))
                 for (a, _), (b, _) in zip(factors, factors[1:]+factors[:1])]
        ordinary = path_minimum(monomers, edges[:-1])
        closing = extend(path_minimum(monomers[1:-1], edges[1:-2]), edges[-1])
        minimum, coefficient = lower_option(ordinary, closing)
    return minimum-sum(k+1 for _, k in factors), sign(len(factors))*coefficient


def eval_at_minus_one(matrix):
    return mat(*(tuple(sum(sign(degree)*coeff for degree, coeff in entry.items())
                       for entry in row) for row in matrix))


def specialization_coordinates(factors):
    h, d, flipped = 0, 0, False
    for a, k in factors:
        if k % 2:
            h, d, flipped = a-h, -d, not flipped
        else:
            h, d = h+a, d+1
    return h, d, flipped


def check_examples():
    weight = ((0, -1, 1), (0, 1, -1), (0, 1, -1))
    unit = ((-1, -3, 2), (1, 3, -2), (1, 3, -2))
    reflection = mat((0, 3, -4), (-1, -4, 4), (-1, -3, 3))

    def translation(h, d):
        return tuple(tuple(add(entry, monomial(0, h*x+d*y))
                           for entry, x, y in zip(i, m, n))
                     for i, m, n in zip(identity, weight, unit))

    assert eval_at_minus_one(H) == translation(1, 0)
    assert eval_at_minus_one(product(J, J, J, J)) == identity
    assert eval_at_minus_one(product(Q, J)) == translation(0, 1)
    assert eval_at_minus_one(product(Q, J, J, J)) == reflection

    examples = (
        (((-1, 0),), None),
        (((2, 0), (0, 2)), None),
        (((-1, 0), (1, 1), (-1, 1)), None),
        (((3, 1), (1, 3), (-1, 0)), None),
        (((1, 0), (0, 0)), (-1, -1)),
        (((1, 1), (0, 1)), (-3, -1)),
        (((1, 0), (0, 1), (0, 0), (0, 1)), (-3, -1)),
        (((1, 0), (0, 1), (1, 0), (0, 1)), (-4, 1)),
    )
    for factors, after_cancellation in examples:
        assert sum(k for _, k in factors) % 2 == 0
        word = product(*(raw_interval(a, k) for a, k in reversed(factors)))
        trace = add(*(word[i][i] for i in range(3)))
        expected_order, expected_lead = matching_prediction(factors)
        order = min(trace)
        if after_cancellation is None:
            assert (order, trace[order]) == (expected_order, expected_lead)
        else:
            assert expected_lead == 0 and expected_order < order
            assert (order, trace[order]) == after_cancellation
        assert order < 0
        h, d, flipped = specialization_coordinates(factors)
        assert not flipped
        assert eval_at_minus_one(word) == translation(h, d)

    assert specialization_coordinates(examples[-2][0]) == (1, 0, False)
    assert specialization_coordinates(examples[-1][0]) == (0, 0, False)


if __name__ == '__main__':
    check_input_identities()
    check_examples()
    print('Checked the sparse input identities, leading trace terms, and specialization.')
