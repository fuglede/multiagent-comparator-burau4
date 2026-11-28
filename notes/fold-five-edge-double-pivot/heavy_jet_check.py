"""Check first and second logarithmic jets for the two heaviest shapes."""

from collections import Counter

from double_pivot import SHAPES, expansion
from remove_trivial_factors import remove_content


def add(*polynomials):
    result = Counter()
    for polynomial in polynomials:
        result.update(polynomial)
    return {key: value for key, value in result.items() if value}


def multiply(left, right):
    result = Counter()
    for a, c in left.items():
        for b, d in right.items():
            result[tuple(sorted(a + b))] += c * d
    return {key: value for key, value in result.items() if value}


def scale(multiplier, polynomial):
    return {key: multiplier * value for key, value in polynomial.items()}


def logarithmic_jets_at_minus_one(raw):
    first = Counter()
    second = Counter()
    for slopes, polynomial in raw:
        for degree, coefficient in polynomial:
            # (-1) raised to degree + slope.m cancels the sign from (-t)^m.
            weight = -coefficient if degree % 2 else coefficient
            power = {(): degree} | {(i,): x for i, x in enumerate(slopes) if x}
            first.update(scale(weight, power))
            second.update(scale(weight, multiply(power, power)))
    return add(first), add(second)


def verify():
    a, b, c, d, e = ({(i,): 1} for i in range(5))
    for sid, summed, sign, affine, remaining, needed in (
        (52, add(a,c), -1, add({():6}, scale(-2,d)),
         scale(2,multiply(b,add(c,scale(-1,a)))), (0,1)),
        (162, add(c,e), 1, add({():-6}, scale(-2,b)),
         scale(2,multiply(d,add(c,scale(-1,e)))), (2,3)),
    ):
        _, _, tokens, required = SHAPES[sid]
        assert all(i in required for i in needed)
        raw, content, denominator = remove_content(expansion(tokens))
        assert tuple(int(x) for _, x in content) == (1,-3,5,-6,5,-3,1)
        assert denominator == 1
        first, second = logarithmic_jets_at_minus_one(raw)
        assert first == scale(sign,summed)
        assert second == add(multiply(summed,add(summed,affine)),remaining)
        # If first = 0, the second derivative is a nonzero constant times
        # the product of the two indicated required exponents.
        print('Excluded', sid, 'by logarithmic jets', first, second, 'required product', needed)
    return {52,162}


if __name__ == '__main__':
    verify()
