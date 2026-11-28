"""Check endpoint summaries for six-turn core by direct exact multiplication."""

from collections import Counter
from random import Random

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



N = 6
rng = Random(514126)
KERNEL = ((0, 1, 0), (1, 0, 1), (1, 0, 1))


def expand(first, last):
    terms = [(first, ())]
    for i in range(N):
        terms = [(target, path + ((i, row, target),))
                 for row, path in terms
                 for target in range(3) if KERNEL[row][target]]
    return [path for row,path in terms if row == last]


def summary(paths, trig, hi, lo, pos, neg, k):
    terms = []
    for path in paths:
        degree, leading, weight = 0, 1, 0
        for i, row, target in path:
            if row == 0:
                continue
            if trig == 1:
                degree += hi[i][row-1][int(target==2)]
                flip = pos[i] % 2 == 0
            else:
                degree += lo[i][row-1][int(target==2)]
                flip = neg[i] % 2 == 0
            if flip == (row == 1):
                leading = -leading
            weight += k[i]
        terms.append((degree, leading, weight))
    d = max(degree for degree,_,_ in terms)
    top = sum(c for m,c,_ in terms if m == d)
    second = (sum(c*w for m,c,w in terms if m == d)
              + sum(c for m,c,_ in terms if m == d-1))
    return d, top, second


def validate(counts):
    powers = [[rng.choice([-3,-2,-1,1,2,3]) for _ in range(rng.randrange(4))]
              for _ in range(N)]
    if sum(map(len,powers)) % 2 == 0:
        powers[rng.randrange(N)].append(rng.choice([-1,1]))
    starts = [0]+[rng.randrange(-8,9) for _ in range(N-1)]
    pos = [sum(p>0 for p in arc) for arc in powers]
    neg = [sum(p<0 for p in arc) for arc in powers]
    h = [1+len(arc)-sum(min(p,0) for p in arc) for arc in powers]
    l = [1+len(arc)+sum(max(p,0) for p in arc) for arc in powers]
    k = [1+sum(abs(p)>1 for p in arc) for arc in powers]
    arcs = [turn(2*a, p) for a,p in zip(starts,powers)]
    turns = [matrix_mul(arc,S) for arc in arcs]
    upper = [((h_i, l_i+a_i),(h_i-a_i,l_i)) for h_i,l_i,a_i in zip(h,l,starts)]
    lower = [((l_i, h_i-a_i+1),(l_i+a_i-1,h_i)) for h_i,l_i,a_i in zip(h,l,starts)]
    r = [1+len(arc) for arc in powers]
    for i in range(N):
        rotate = lambda seq: seq[i:]+seq[:i]
        B = rotate(turns)
        G = B[0]
        for step in B[1:]:
            G = matrix_mul(G, step)
        diag = G[0][0]
        assert all(m%2==0 for m in diag)
        assert sum(c*(-1)**((m//2)%2) for m,c in diag.items()) == 1
        at_i = [sum(c for m, c in diag.items() if (m//2)%4 == j) for j in range(4)]
        assert (at_i[0]-at_i[2], at_i[1]-at_i[3]) == ((-1)**sum(rotate(r)[1::2]), 0)
        for j in (0,1):
            paths = expand(0,j)
            for trig in (1,-1):
                d, top, second = summary(paths, trig, rotate(upper), rotate(lower),
                                         rotate(pos),rotate(neg),rotate(k))
                actual = G[0][j]
                assert all(trig*m//2 <= d for m in actual)
                assert actual.get(trig*2*d,0) == top
                assert actual.get(trig*2*(d-1),0) == second
                counts[j,trig,top==0,second==0] += 1


def main():
    counts = Counter()
    for _ in range(4000):
        validate(counts)
    print("Checked 4000 exact products, 24000 rotations, and 96000 endpoint-pair computations.")
    for key, count in sorted(counts.items()):
        print(key, count)


if __name__ == "__main__":
    main()
