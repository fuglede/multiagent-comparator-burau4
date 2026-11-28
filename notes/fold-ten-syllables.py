"""Test degree-four closed-path moment conditions in five syllable pairs."""

from collections import defaultdict
from itertools import combinations, permutations

ZERO = (0,) * 4
ONE = {ZERO: 1}


def plus(left, right, sign=1):
    output = dict(left)
    for exponent, coefficient in right.items():
        output[exponent] = output.get(exponent, 0) + sign * coefficient
    return {k: c for k, c in output.items() if c}


def times(left, right):
    output = defaultdict(int)
    for a, c in left.items():
        for b, d in right.items():
            output[tuple(i + j for i, j in zip(a, b))] += c * d
    return {k: c for k, c in output.items() if c}


def product(values):
    output = ONE
    for value in values:
        output = times(output, value)
    return output


def add(values):
    result = {}
    for value in values:
        result = plus(result, value)
    return result


def sign(value):
    return (value > 0) - (value < 0)


def compare(left, right):
    return plus(left, right, -1)


def consistent_orders(p):
    dx = [sign(p[i] - p[i-1]) for i in range(5)]
    # Fix the sign of the barycentric weights so even ranks have positive y.
    for q in permutations(range(5)):
        dy = [sign(q[(i+1) % 5] - q[i]) for i in range(5)]
        if all(dy[i] == (-1)**p[i] for i in range(5)) and len(
            {dx[i] * (-1)**q[i] for i in range(5)}
        ) == 1:
            yield q


def moments(p):
    ranked_x = [{}]
    for i in range(4):
        gap = {tuple(int(j == i) for j in range(4)): 1}
        ranked_x.append(plus(ranked_x[-1], gap))
    ranked_y_steps = []
    for k in range(5):
        factors = [compare(ranked_x[j], ranked_x[i])
                   for i, j in combinations(range(5), 2) if k not in (i,j)]
        ranked_y_steps.append({m: (-1)**k * c for m,c in product(factors).items()})
    x = [ranked_x[k] for k in p]
    y_step = [ranked_y_steps[k] for k in p]
    y = [{}]
    for step in y_step:
        y.append(plus(y[-1], step))
    assert not y[-1]
    assert not add(times(pos, step) for pos, step in zip(x, y_step))
    assert not add(times(times(pos, pos), step) for pos, step in zip(x, y_step))
    x_step = [compare(x[i], x[i-1]) for i in range(5)]
    y_sq = [times(pos, pos) for pos in y]
    return (
        add(times(step, sq) for step,sq in zip(x_step,y_sq)),
        add(times(times(pos,pos), compare(y_sq[i+1], y_sq[i])) for i,pos in enumerate(x)),
    )


def coefficient_signs(poly):
    return tuple(sorted({sign(value) for value in poly.values()}))



def divided(poly, factor):
    lead = max(factor)
    leading = factor[lead]
    rem = dict(poly)
    result = {}
    while rem:
        key = max(rem)
        coefficient = rem[key]
        exponent = tuple(x-y for x,y in zip(key, lead))
        if min(exponent) < 0 or coefficient % leading:
            return None
        term = {exponent: coefficient // leading}
        result.update(term)
        rem = compare(rem, times(factor, term))
    return result


positions = [{}]
for i in range(4):
    positions.append(plus(positions[-1], {tuple(int(j == i) for j in range(4)): 1}))
positive_differences = [compare(positions[j], positions[i]) for i, j in combinations(range(5), 2)]


def strip(poly):
    if not poly:
        return poly
    for difference in positive_differences:
        while (quotient := divided(poly, difference)) is not None:
            poly = quotient
    return poly


def coefficient(poly, variable, order):
    return {tuple(0 if i==variable else x for i,x in enumerate(m)):c
            for m,c in poly.items() if m[variable]==order}


def eliminate(poly, variable, top, bottom):
    orders = max(m[variable] for m in poly)
    return add(times(coefficient(poly, variable, i),
                     product([top]*i + [bottom]*(orders-i))) for i in range(orders+1))


def proportional(left, right):
    if not left or left.keys() != right.keys():
        return False
    leading = next(iter(left))
    return all(value * right[leading] == right[exponent] * left[leading]
               for exponent, value in left.items())


def scaled(poly, scale):
    return {m: scale*c for m,c in poly.items() if scale*c}


def variable(i):
    return {tuple(int(i == j) for j in range(4)): 1}


def main():
    a,b,c,d = (variable(i) for i in range(4))
    difference = compare(b,d)
    total = plus(b,d)
    bd = times(b,d)
    dd = times(d,d)
    bb = times(b,b)
    golden = compare(compare(bb,bd),dd)
    inverse_golden = compare(plus(bb,bd),dd)
    first_top = compare(add((dd,times(c,d),bd)),bb)
    second_top = add((scaled(dd,-1),scaled(times(c,d),-2),scaled(bd,-1),times(b,c),bb))
    third_top = times(b,plus(c,d))
    first_result = times(difference, compare(
        plus(times(c,c),times(compare(scaled(d,3),b),c)), golden
    ))
    table = {
        (0,1,2,4,3): (first_top,difference,first_result),
        (0,3,4,2,1): (first_top,difference,first_result),
        (0,1,3,4,2): (second_top,scaled(difference,-1),times(difference,golden)),
        (0,2,4,3,1): (second_top,scaled(difference,-1),times(difference,golden)),
        (0,3,1,2,4): (third_top,difference,times(difference,inverse_golden)),
        (0,4,2,1,3): (third_top,difference,times(difference,inverse_golden)),
        (0,3,2,1,4): (times(b,c),total,times(total,golden)),
        (0,4,1,2,3): (times(b,c),total,times(total,golden)),
    }
    order_exclusions = 0
    sign_exclusions = 0
    checked = set()
    for p in permutations(range(5)):
        if p[0] != 0:
            continue
        if not list(consistent_orders(p)):
            order_exclusions += 1
            continue
        horizontal, mixed = map(strip,moments(p))
        if any(len(coefficient_signs(poly)) == 1 for poly in (horizontal,mixed)):
            sign_exclusions += 1
            continue
        expected_top, expected_bottom, expected_result = table[p]
        assert max(m[0] for m in mixed) == 1
        top = scaled(coefficient(mixed,0,0),-1)
        bottom = coefficient(mixed,0,1)
        # Top and bottom must use the same scale.
        assert proportional(plus(top,times(a,bottom)),
                            plus(expected_top,times(a,expected_bottom)))
        assert proportional(strip(eliminate(horizontal,0,top,bottom)), expected_result)
        checked.add(p)
    assert (order_exclusions,sign_exclusions,len(checked)) == (8,8,8)
    assert checked == table.keys()
    print("Checked all 24 cyclic height orders, including eight exact elimination rows.")


if __name__ == "__main__":
    main()
