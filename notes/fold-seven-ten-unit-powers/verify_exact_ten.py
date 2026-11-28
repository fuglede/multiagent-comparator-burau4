"""Verify profile coverage and calibrate the finite trace sweep independently."""
from itertools import product
from pathlib import Path
from subprocess import check_output


def profiles():
    count_words = []
    for seq in product(range(4), repeat=7):
        if sum(seq) != 3:
            continue
        if seq == min(seq[i:] + seq[:i] for i in range(7)):
            count_words.append(''.join(map(str, seq)))
    assert len(count_words) == 12
    return {(seq, str(mask)) for seq in count_words for mask in range(8)}


def parse(lines, order):
    report = {}
    for row in lines.splitlines()[:-1]:
        seq, mask, tested, survived = row.split()
        assert (seq, mask) not in report and int(tested) == order**6
        report[seq, mask] = int(survived)
    assert set(report) == profiles()
    return report


def direct(order, modulus, z, seq, signs):
    inverse = pow(z, -1, modulus)
    t, inv_t = (-z) % modulus, (-inverse) % modulus
    s = (t + inv_t) % modulus
    p, q = (s - 1) % modulus, (1 - t) % modulus
    edge = ((1, 0, 0), (0, p, s*(1-inv_t) % modulus), (0, q, (-p) % modulus))
    swap = ((0, 1, 0), (1, 0, 0), (0, 0, 1))
    identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

    def multiply(first, second):
        return tuple(tuple(sum(x*y for x, y in zip(row, column)) % modulus
                           for column in zip(*second)) for row in first)

    def power(k):
        return ((pow(-inv_t, k, modulus), 0, 0), (0, pow(-t, k, modulus), 0), (0, 0, 1))

    factors, index = [], 0
    for slot, count in enumerate(map(int, seq)):
        inside = tuple((-1 if signs >> j & 1 else 1) for j in range(index, index+count))
        index += count
        options = []
        for initial in (range(order) if slot else [0]):
            arc = multiply(power(initial), edge)
            for k in inside:
                arc = multiply(multiply(arc, power(k)), edge)
            options.append(multiply(multiply(arc, power(-initial-sum(inside))), swap))
        factors.append(options)
    total = 0
    for choices in product(*factors):
        value = identity
        for factor in choices:
            value = multiply(value, factor)
        total += sum(value[i][i] for i in range(3)) % modulus == 1
    return total


first = parse(Path('exact-ten-unit-order7.log').read_text(), 7)
second = parse(Path('exact-ten-unit-order11.log').read_text(), 11)
assert sum(first.values()) == 8
assert sum(second.values()) == 4
assert all(not first[key] or not second[key] for key in profiles())
print('Every one of 96 signed profiles is excluded by at least one exact field.')

control = parse(check_output(['./exact_ten_unit_powers', '7', '2', '3'], text=True), 3)
for (seq, mask), expected in sorted(control.items()):
    assert direct(3, 7, 2, seq, int(mask)) == expected, (seq, mask)
print('Independent direct 7-term products match all 69,984 phase choices at order three.')
