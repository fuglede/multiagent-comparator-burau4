"""Symbolically accelerate the rail return on affine weight families."""

from argparse import ArgumentParser
from dataclasses import dataclass, replace
from pathlib import Path
from runpy import run_path

source = run_path(str(Path(__file__).with_name("arc-pair-search.py")))
PORTS, EVENTS = source["PORTS"], source["EVENTS"]


@dataclass(frozen=True)
class Affine:
    slope: int
    base: int

    def __add__(self, other):
        if isinstance(other, int):
            return Affine(self.slope, self.base + other)
        return Affine(self.slope + other.slope, self.base + other.base)

    __radd__ = __add__

    def __neg__(self):
        return Affine(-self.slope, -self.base)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, scale):
        assert isinstance(scale, int)
        return Affine(self.slope * scale, self.base * scale)

    __rmul__ = __mul__

    def __floordiv__(self, divisor):
        assert divisor > 0 and self.slope % divisor == 0, (self, divisor)
        return Affine(self.slope // divisor, self.base // divisor)

    def __call__(self, parameter):
        return self.slope * parameter + self.base

    def __le__(self, other):
        difference = other - self
        if difference.slope >= 0 and difference.base >= 0:
            return True
        if difference.slope <= 0 and difference.base < 0:
            return False
        raise ValueError(f"Comparison changes sign: {self} <= {other}")

    def __lt__(self, other):
        return self + 1 <= other


ZERO = Affine(0, 0)
ONE = Affine(0, 1)


@dataclass(frozen=True)
class Rule:
    lower: Affine
    upper: Affine
    translation: Affine
    deck: int
    terms: tuple
    landings: tuple = ()


def side_rules(weights, departure):
    rules = []

    def visit(port, lower, upper, shift, deck, terms, started):
        if not lower < upper:
            return
        if port[0] == 14 and started:
            assert port[1] == 1 - departure
            rules.append(Rule(lower, upper, shift, deck, terms))
            return
        before, sign, after = EVENTS.get(port, (0, 0, 0))
        deck += before
        if sign:
            terms = (*terms, (deck, sign))
        deck += after
        side, (large, left, right) = PORTS[port[0], 1 - port[1]]
        if side == 0:
            split = weights[left[0]] - shift
            visit(left, lower, min(upper, split), shift, deck, terms, True)
            visit(right, max(lower, split), upper, shift - weights[left[0]], deck, terms, True)
        else:
            offset = weights[right[0]] if side == 1 else ZERO
            visit(large, lower, upper, shift + offset, deck, terms, True)

    visit((14, departure), ZERO, weights[14], ZERO, 0, (), False)
    return rules


def concatenate(first_rules, second_rules):
    result = []
    for first in first_rules:
        for second in second_rules:
            low = max(first.lower, second.lower - first.translation)
            high = min(first.upper, second.upper - first.translation)
            if low < high:
                terms = first.terms + tuple((first.deck + offset, sign)
                                             for offset, sign in second.terms)
                landings = first.landings + tuple(first.translation + offset
                                                  for offset in second.landings)
                result.append(Rule(low, high, first.translation + second.translation,
                                   first.deck + second.deck, terms, landings))
    return result


def check_landings(rule, lane, repeats, target, final):
    delta = rule.translation
    for i, offset in enumerate(rule.landings):
        distance = target - lane - offset
        can_hit_at_end = final and i + 1 == len(rule.landings)
        if delta.slope or delta.base == 0:
            assert (can_hit_at_end and repeats == ONE and distance == ZERO
                    or distance < ZERO or ZERO < distance)
            continue
        stride = delta.base
        assert distance.slope % stride == 0
        if distance.base % stride:
            continue
        index = Affine(distance.slope // stride, distance.base // stride)
        assert index < ZERO or repeats <= index or can_hit_at_end and index == repeats - 1


def path_schedule(rules, lane, turns, finish):
    schedule = []
    start = lane
    height = ZERO
    while ZERO < turns:
        (rule,) = (rule for rule in rules if rule.lower <= lane < rule.upper)
        delta = rule.translation
        if delta.slope:
            repeats = ONE
        elif delta.base == 0:
            repeats = turns
        else:
            distance = rule.upper - 1 - lane if delta.base > 0 else lane - rule.lower
            repeats = min(turns, distance // abs(delta.base) + 1)
        assert ZERO < repeats
        assert (height.slope % 2 == 0 and repeats.slope % 2 == 0), (height, repeats)
        check_landings(rule, lane, repeats, start, False)
        check_landings(rule, lane, repeats, finish, repeats == turns)
        schedule.append((height, repeats, rule))
        height += repeats * rule.deck
        if delta.slope:
            lane += delta
        else:
            lane += repeats * delta.base
        turns -= repeats
        assert len(schedule) <= 256, (lane, turns, rule)
    assert lane == finish
    return schedule


def specialized_sums(schedule, parameter):
    at_minus_one = derivative = 0
    for height, repeats, rule in schedule:
        height, repeats = height(parameter), repeats(parameter)
        if rule.deck % 2:
            alternating = repeats % 2
            weighted_indices = (-1 if repeats % 2 == 0 else 1) * (repeats // 2)
        else:
            alternating = repeats
            weighted_indices = repeats * (repeats - 1) // 2
        for offset, sign in rule.terms:
            level = height + offset
            coefficient = sign * (-1 if level % 2 else 1)
            at_minus_one += coefficient * alternating
            derivative -= coefficient * (level * alternating + rule.deck * weighted_indices)
    return at_minus_one, derivative


def families(q, parity):
    h = 4 * q
    if parity == 0:
        yield h + 3*q - 2, 3*q - 2, q + 3, 3*q + 1, h
        yield h + q + 2, q + 2, 3*q + 1, q + 3, h
    else:
        yield h + q + 1, q + 1, q + 2, 3*q + 2, h
        yield h + 3*q - 1, 3*q - 1, q + 2, 3*q + 2, h
        yield h - q - 1, q + 1, 3*q + 2, q + 2, h
        yield h + q + 1, q + 1, 3*q + 2, q + 2, h
        yield h + q + 3, q + 3, q + 2, 3*q + 2, h + 4
        yield h + 5 - q, q + 3, 3*q + 2, q + 2, h + 4


def verify_family(parameters, q, parity, steps):
    a,b,c,d,h = parameters
    weights = source["track_weights"](*parameters)
    assert all(ZERO <= width for width in weights)
    assert (a+b)//2 - min(b, weights[8]) == 2*q
    assert d < h and (b+h < a+c or b < c)
    assert a+c < b+h or a+c < 2*h or a+b+c < 3*h or b+c < 2*h
    assert c < h and b+d < a+h and d < a and (a+b < d+h or b < d)
    assert sum(weights[i] == ZERO for i in (8, 9, 12)) == 1
    assert max(min(weights[8], weights[9]), weights[12]) == Affine(0,4)
    assert all(value.slope % 2 == 0 for value in (a,b,c,d,h))
    assert all(value.base % 2 == 0 for value in (a,b,h))
    assert c.base % 2 == d.base % 2 == 1
    assert max(c,d) - 3*min(c,d) == Affine(0, -4 if parity else -8)

    rules = concatenate(side_rules(weights, 1), side_rules(weights, 0))
    rules = [replace(rule, landings=(rule.translation,)) for rule in rules]
    if steps == 2:
        rules = concatenate(rules, rules)
    try:
        schedule = path_schedule(rules, c, h // (2*steps), 2*h-d)
    except (ValueError, AssertionError) as e:
        raise RuntimeError((q, steps, parameters, e)) from e
    results = [specialized_sums(schedule,p) for p in range(3)]
    assert all(value == 0 for value,_ in results)
    sign = 1 if results[0][1] > 0 else -1
    for p,(_, derivative) in enumerate(results):
        value = q(p)
        expected = value*(value-2)//2 if parity == 0 else (value+1)*(value+3)//2
        assert derivative == sign * expected, (parameters,p,derivative,expected)
        if p == 0:
            concrete = tuple(weight(p) for weight in parameters)
            polynomial = source["arc_polynomial"](source["track_weights"](*concrete), 2*value)
            actual = sum(d*c*(-1 if d%2==0 else 1) for d,c in polynomial.items())
            assert actual == derivative
    return len(schedule)


def check_census(path):
    expected = set()
    for q in range(2,121):
        sign = q%2
        for parameters in families(q,sign):
            expected.add((2*q,4,*parameters,int(parameters[-1] != 4*q)))
            if q < 48:
                assert source["eligible"](parameters,2*q)
                poly = source["arc_polynomial"](source["track_weights"](*parameters),2*q)
                assert poly and sum(c*(-1 if d%2 else 1) for d,c in poly.items()) == 0
                derivative = sum(d*c*(-1 if d%2==0 else 1) for d,c in poly.items())
                if q == 2:
                    assert derivative == 0 and sum(d*c for d,c in poly.items()) == 8
                else:
                    expected_derivative = q*(q-2)//2 if sign==0 else (q+1)*(q+3)//2
                    assert abs(derivative) == expected_derivative
    actual = {tuple(map(int,line.split())) for line in path.read_text().splitlines()}
    assert actual == expected
    print(f"Matched all {len(actual)} balanced profiles through 240 intersections.")

    # Independently follow every eligible small track with the full lane routine.
    direct = set()
    for n in range(2,29,2):
        for parameters in set(source["representative_weights"](n)):
            if not source["eligible"](parameters,n):
                continue
            weights = source["track_weights"](*parameters)
            left_band = min(weights[8],weights[9])
            right_band = weights[12]
            if (left_band,right_band) not in ((4,0),(0,4)):
                continue
            polynomial = source["arc_polynomial"](weights,n)
            if polynomial is not None and sum(c*(-1 if d%2 else 1) for d,c in polynomial.items()) == 0:
                direct.add((n,4,*parameters,int(left_band != 0)))
    assert direct == {row for row in actual if row[0] <= 28}
    print(f"Confirmed all {len(direct)} small balanced profiles by the full lane evaluation.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("census", type=Path, help="native balanced profiles through 240 intersections")
    check_census(parser.parse_args().census)
    maximum = counts = 0
    for base in range(48,72):
        q = Affine(24,base)
        subfamilies = list(families(q, base%2))
        # The families whose middle shifts are near a half turn use two returns.
        block_sizes = (1,1) if base%2==0 else (2,1,2,1,2,2)
        for values, size in zip(subfamilies, block_sizes, strict=True):
            maximum = max(maximum, verify_family(values,q,base%2,size))
            counts += 1
    print(f'Verified {counts} affine residue classes with at most {maximum} accelerated pieces.')


if __name__ == "__main__":
    main()
