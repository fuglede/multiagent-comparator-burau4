"""Audit five-gap support constraints by exact matrix multiplication in x, z=x²=-t."""
from collections import Counter
from random import Random

RNG = Random(58217)
ONE = {0: 1}
ZERO = {}
S = ((ZERO, ONE, ZERO), (ONE, ZERO, ZERO), (ZERO, ZERO, ONE))
T = (
    (ONE, ZERO, ZERO),
    (ZERO, {-2: -1, 0: -1, 2: -1}, {-4: -1, -2: -1, 0: -1, 2: -1}),
    (ZERO, {0: 1, 2: 1}, {-2: 1, 0: 1, 2: 1}),
)


def matrix_mul(a, b):
    rows = []
    for row in a:
        entries = []
        for col in zip(*b):
            total = Counter()
            for left, right in zip(row, col):
                for m, c in left.items():
                    for n, d in right.items():
                        total[m+n] += c*d
            entries.append({i: count for i, count in total.items() if count})
        rows.append(tuple(entries))
    return tuple(rows)


def A(power):
    return (({-power: 1}, ZERO, ZERO), (ZERO, {power: 1}, ZERO), (ZERO, ZERO, ONE))


def turn(start, powers):
    end = -2*sum(powers)-start
    product = A(start)
    for p in powers:
        product = matrix_mul(matrix_mul(product, T), A(2*p))
    return matrix_mul(matrix_mul(product, T), A(end))


def varied_case(case):
    powers = [[RNG.choice([-3, -2, -1, 1, 2, 3]) for _ in range(RNG.randrange(4))]
              for i in range(5)]
    if sum(map(len, powers)) % 2 == 0:
        powers[RNG.randrange(5)].append(RNG.choice([-2, -1, 1, 2]))
    h = [1+len(arc)-sum(min(0, m) for m in arc) for arc in powers]
    l = [1+len(arc)+sum(max(0, m) for m in arc) for arc in powers]
    phase = [RNG.randrange(-15, 16) for _ in range(5)]
    orientation = RNG.choice([1, -1])
    excursion = RNG.randrange(-2, 4)
    i = RNG.randrange(5)
    for j in (i, (i+1) % 5):
        if orientation > 0:
            phase[j] = l[(j+2) % 5]+excursion
        else:
            phase[j] = -h[(j+2) % 5]-excursion
    change = (i+RNG.randrange(2, 5)) % 5
    phase[change] += sum(h)-sum(l)-sum(phase)
    starts = {0: case % 2}
    for j in (0, 2, 4, 1):
        starts[(j+2) % 5] = starts[j]+2*(phase[(j-1) % 5]+sum(powers[j]))
    for j in range(5):
        assert 2*phase[(j-1) % 5] == -2*sum(powers[j])-starts[j]+starts[(j+2) % 5]
    return powers, h, l, phase, [starts[j] for j in range(5)]


def audit_case(case, counts):
    powers, h, l, phase, starts = varied_case(case)
    arcs = [turn(start, word) for start, word in zip(starts, powers)]
    weights = [1+sum(abs(m)>1 for m in word) for word in powers]
    positive = [sum(m>0 for m in word)%2 == 0 for word in powers]
    negative = [sum(m<0 for m in word)%2 == 0 for word in powers]
    for i, arc in enumerate(arcs):
        for a,b in ((1,1),(1,2),(2,1),(2,2)):
            entry = arc[a][b]
            hi, lo = max(entry), min(entry)
            assert entry.get(hi-2, 0) == weights[i]*entry[hi]
            assert entry.get(lo+2, 0) == weights[i]*entry[lo]
        assert max(arc[1][1])==2*h[i] and min(arc[1][1])==-2*l[i]
    turns = [matrix_mul(arc, S) for arc in arcs]
    for i in range(5):
        product = turns[i]
        for j in range(1, 5):
            product = matrix_mul(product, turns[(i+j) % 5])
        assert all(exponent % 2 == 0 for polynomial in product[0][:2] for exponent in polynomial)
        row11 = product[0][0]
        row12 = product[0][1]
        q,r = (i+2) % 5, (i+3) % 5
        width12 = sum(h[(i+j) % 5]+l[(i+j) % 5] for j in (1, 2, 3))
        for direction, signs in ((1, positive), (-1, negative)):
            if direction == 1:
                b,c = phase[i]-l[q],phase[(i+1)%5]-l[r]
                bound = sum(l)-l[i]+phase[r]
            else:
                b,c = -h[q]-phase[i],-h[r]-phase[(i+1)%5]
                bound = sum(h)-h[i]-phase[r]
            bound += max(0,b,c)
            u,v = signs[q], signs[r]
            tie1 = b==0 and c<0 and u
            tie2 = c==0 and b<0 and v
            tie3 = b==c and b>0 and u!=v
            cancel = tie1 or tie2 or tie3
            deeper = (
                (tie1 and weights[q]==1 and c==-1 and v)
                or (tie2 and weights[r]==1 and b==-1 and u)
                or (tie3 and (weights[q]-weights[r]==(1 if v else -1)
                              if b==1 else weights[q]==weights[r]))
            )
            observed = max(direction*exponent//2 for exponent in row11) if row11 else None
            if not deeper:
                assert observed == bound-int(cancel), (
                    case, i, direction, b, c, u, v, weights[q], weights[r], observed, bound)
            else:
                assert observed is None or observed <= bound-2
            counts[direction, tie1, tie2, tie3, deeper] += 1
            width12 += max(0,b)-int(b==0 and u)
        assert row12 and (max(row12)-min(row12))//2 == width12


counts = Counter()
for i in range(5000):
    audit_case(i, counts)
print("Checked 5000 independent exact products, 25000 rotations, and 50000 endpoints.")
for key,val in sorted(counts.items()):
    print(key, val)
