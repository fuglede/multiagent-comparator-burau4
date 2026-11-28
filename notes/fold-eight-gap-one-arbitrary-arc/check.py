"""Check that seven simple tail arcs force a palindrome at eight odd gaps."""

from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


seven_gap_check = Path(__file__).resolve().parents[1] / 'fold-seven-gap-one-arbitrary-arc' / 'check.py'
specification = spec_from_file_location('seven_gap_check', seven_gap_check)
assert specification is not None and specification.loader is not None
affine = module_from_spec(specification)
specification.loader.exec_module(affine)

ZERO = affine.ZERO_EXPONENT
Z = affine.UNIT_EXPONENT
P = {Z: -1, ZERO: -1, affine.affine_scale(Z, -1): -1}


def phase(index):
    if index <= 2:
        return ZERO
    return tuple(int(i == index - 3) for i in range(affine.AFFINE_WIDTH))


def reciprocal_difference(polynomial):
    result = Counter(polynomial)
    result.subtract({affine.affine_scale(exponent, -1): c for exponent, c in polynomial.items()})
    return {exponent: c for exponent, c in result.items() if c}


def shift(polynomial, exponent):
    return {affine.affine_add(term, exponent): c for term, c in polynomial.items()}


def first_diagonal():
    # Start in row two of the simple turns because the tail starts with S.
    q = {ZERO: 1, Z: 1}
    s = {Z: -1, affine.affine_scale(Z, -1): -1}
    b = affine.affine_multiply(s, {ZERO: 1, affine.affine_scale(Z, -1): 1})
    neg_p = {power: -c for power, c in P.items()}
    multiply = affine.affine_multiply
    first, second, third = {}, {ZERO: 1}, {}
    for index in range(1, 8):
        next_first = Counter(multiply(second, P))
        next_first.update(multiply(third, shift(q, affine.affine_scale(phase(index), -1))))
        next_third = Counter(multiply(second, shift(b, phase(index))))
        next_third.update(multiply(third, neg_p))
        first, second, third = next_first, first, next_third
    return first


def reciprocity_equation():
    # The five groups are the paths in (V11-p^4)/(p(1-p^2)).
    p2 = affine.affine_multiply(P, P)
    p3 = affine.affine_multiply(P, p2)
    p4 = affine.affine_multiply(p3, P)
    delta = Counter({ZERO: 1})
    delta.subtract(p2)
    p_delta = affine.affine_multiply(P, delta)
    groups = (
        ({exponent: -c for exponent, c in p2.items()}, ((1, -3), (3, -5), (5, -7))),
        ({exponent: -c for exponent, c in p3.items()}, ((1, -5), (3, -7))),
        ({exponent: -c for exponent, c in p4.items()}, ((1, -7),)),
        (delta, ((1, -2, 4, -5), (1, -2, 6, -7), (3, -4, 6, -7))),
        (p_delta, ((1, -4, 6, -7), (1, -3, 5, -7), (1, -2, 4, -7))),
    )
    result = Counter()
    for weights, paths in groups:
        for path in paths:
            phase_exponent = ZERO
            for entry in path:
                signed_phase = affine.affine_scale(phase(abs(entry)), 1 if entry > 0 else -1)
                phase_exponent = affine.affine_add(phase_exponent, signed_phase)
            for exponent, c in weights.items():
                total = affine.affine_add(phase_exponent, exponent)
                result[total] += c
                result[affine.affine_scale(total, -1)] -= c
    equation = {exponent: c for exponent, c in result.items() if c}
    expanded = affine.affine_multiply(equation, p_delta)
    assert {exponent: c for exponent, c in expanded.items() if c} == reciprocal_difference(first_diagonal())
    return equation


def main():
    nodes, leaves = affine.classify_zero_support(reciprocity_equation())
    differences = [affine.affine_add(phase(i), affine.affine_scale(phase(8-i), -1)) for i in (1, 2, 3)]
    assert nodes == 62470 and len(leaves) == 212
    for leaf in leaves:
        assert set(affine.project(dict.fromkeys(differences, 1), leaf)) <= {ZERO}
    print(f'{nodes:,} affine states and {len(leaves)} vanishing leaves, all palindromic.')


if __name__ == '__main__':
    main()
