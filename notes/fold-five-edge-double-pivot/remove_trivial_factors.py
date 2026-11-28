"""Remove factors that cannot vanish when required exponents are nonzero."""

from collections import Counter, defaultdict


def divide_if_possible(raw, index):
    groups = defaultdict(Counter)
    for slopes, polynomial in raw:
        offset = slopes[index]
        rest = slopes[:index] + slopes[index+1:]
        for degree, c in polynomial:
            groups[rest, degree][offset] += c
    if not groups or any(sum(coefficients.values()) for coefficients in groups.values()):
        return None

    result = defaultdict(dict)
    for (rest, degree), coefficients in groups.items():
        running = 0
        for offset in range(min(coefficients), max(coefficients)):
            running -= coefficients[offset]
            if running:
                slopes = rest[:index] + (offset,) + rest[index:]
                result[slopes][degree] = running
    return tuple((slopes, tuple(poly.items())) for slopes, poly in result.items())


def remove_factors(raw, required):
    removed = []
    for i in required:
        while (quotient := divide_if_possible(raw, i)) is not None:
            raw = quotient
            removed.append(i)
    return raw, tuple(removed)


def quotient_remainder(dividend, divisor):
    remainder = list(dividend)
    quotient = [0] * (len(remainder) - len(divisor) + 1)
    while len(remainder) >= len(divisor):
        scale = remainder[-1] / divisor[-1]
        shift = len(remainder) - len(divisor)
        quotient[shift] = scale
        for i, coefficient in enumerate(divisor, shift):
            remainder[i] -= scale * coefficient
        while remainder and not remainder[-1]:
            remainder.pop()
    return quotient, remainder


def remove_content(raw):
    """Divide out scalar Laurent content, which is independent of all exponents."""
    from fractions import Fraction
    from math import lcm

    content = []
    polynomials = []
    for slopes, terms in raw:
        lower = min(d for d, _ in terms)
        upper = max(d for d, _ in terms)
        dense = [Fraction(0)] * (upper - lower + 1)
        for d, c in terms:
            dense[d-lower] = Fraction(c)
        polynomials.append((slopes, lower, dense))
        if len(content) == 1:
            continue
        rhs = dense
        while rhs:
            _, remainder = quotient_remainder(content, rhs)
            content, rhs = rhs, remainder
        content = [c / content[-1] for c in content]
    if len(content) <= 1:
        return raw, ((0, 1),), 1

    result = []
    for slopes, lower, dense in polynomials:
        quotient, remainder = quotient_remainder(dense, content)
        assert not remainder
        result.append((slopes, tuple((lower+i, c) for i, c in enumerate(quotient) if c)))
    denominator = lcm(*(c.denominator for _, polynomial in result for _, c in polynomial))
    result = tuple((slopes, tuple((d, int(c*denominator)) for d,c in polynomial))
                   for slopes, polynomial in result)
    return result, tuple(enumerate(content)), denominator
