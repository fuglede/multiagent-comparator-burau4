"""Exact overlap certificates for nonzero two-connector differences of size at most seven."""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache
from itertools import chain
from math import isqrt
from pathlib import Path
from runpy import run_path

ARITHMETIC = run_path(str(Path(__file__).resolve().parents[1] / 'fold-seven-gap-three-two-c-zero' / 'check.py'))
add, multiply, divide, certify = (
    ARITHMETIC[name] for name in ('add', 'multiply', 'divide', 'certify')
)
A = (1, 3, 5, 6, 5, 3, 1)
AXIS = (-1, -1, -1)
D2 = tuple(-x for x in multiply(AXIS, AXIS))
DELTA = add((0, 0, 1), D2)
SHIFT = (1, -2, 1)
U = multiply(A, SHIFT)
PREFIX = {-7: 19, -6: 21, -5: 24, -4: 23, -3: 32, -2: 12, -1: 12,
          1: 14, 2: 18, 3: 27, 4: 26, 5: 28, 6: 24, 7: 21}
CUTOFF = {-7: 30, -6: 34, -5: 40, -4: 38, -3: 56, -2: 16, -1: 16,
          1: 19, 2: 26, 3: 43, 4: 40, 5: 43, 6: 34, 7: 27}

PHI7 = (1,)*7
SEVENTH_TRACE = (-1,-1,2,1)
EXCEPTIONS = {
    (-7, 1): ((-1,-1,-1,0,1,1), (1,1,2,1,1,1), Fraction(-3,2), Fraction(-283,512)),
    (-7, 4): ((-1,0,0,1,1), (-1,-2,-3,-2,-1,0,1,1), Fraction(1), Fraction(-24)),
    (-5, 5): ((-1, -1, 0, 1, 1, 1), (1, 1, 2, 1, 1, 1), Fraction(-3, 2), Fraction(-89, 256)),
    (-3, 3): ((-1, 0, 0, 1, 1), (1, 2, 2, 1, 1), Fraction(-3, 2), Fraction(-17, 64)),
    (2, 2): ((1, 1, 2, 2, 1), (-1, -1, 0, 1, 1, 1), Fraction(3, 2), Fraction(-18025, 256)),
    (3, 9): ((1, 1, 0, 1, 0, 1, 1, 1, 1), (-1, -1, -1, -1, -1, 0, 1, 2, 2, 1),
             Fraction(-3, 2), Fraction(-194333, 65536)),
}


def low_part(c):
    return add((0,)*max(0, -c)+DELTA, (0,)*max(0, c)+D2)


def autocorrelation(a, k):
    return sum(a[i]*a[i+k] for i in range(len(a)-k))


def first_psd_failure(coefficients, max_size=12):
    rows = [[Fraction(coefficients[abs(i-j)] if abs(i-j)<len(coefficients) else 0)
             for j in range(max_size)] for i in range(max_size)]
    for k in range(max_size):
        pivot = rows[k][k]
        if pivot < 0:
            return k+1
        if pivot == 0:
            offender = next((j for j in range(k+1, max_size) if rows[k][j]), None)
            if offender is not None:
                return offender+1
        else:
            for i in range(k+1, max_size):
                if rows[k][i]:
                    coefficient = rows[k][i]/pivot
                    for j in range(i, max_size):
                        rows[i][j] -= coefficient*rows[k][j]
                        rows[j][i] = rows[i][j]
    return 0


def check_prefix(c):
    high, low = U, multiply(low_part(c), SHIFT)
    target = multiply(high, low)
    assert high[0] == 1 and low[0] == -1
    wanted = {(high, low), (tuple(-v for v in low), tuple(-v for v in high))}
    budget = sum(x*x for x in chain(high, low))
    length = PREFIX[c]
    degree = 2*length-1
    maximum_failure = 0

    @cache
    def bad_pair(a, b):
        nonlocal maximum_failure
        if (a, b) in wanted or multiply(a, b) != target:
            return 0
        h = [autocorrelation(high, j)+autocorrelation(low, j)
             -autocorrelation(a, j)-autocorrelation(b, j)
             for j in range(max(map(len, (a, b, high, low))))]
        failure = first_psd_failure(h)
        maximum_failure = max(maximum_failure, failure)
        return failure

    states = [((1,), (-1,), 2, 1, 1)]
    for j in range(1, length):
        changed = []
        for a, b, weight, end_a, end_b in states:
            target_coefficient = target[j] if j < len(target) else 0
            cross = sum(a[i] * b[j-i] for i in range(1, j))
            residual = target_coefficient - cross
            limit = isqrt(budget - weight)
            for x in range(-limit, limit + 1):
                y = residual+x
                updated = weight+x*x+y*y
                if updated > budget:
                    continue
                a1, b1 = a+(x,), b+(y,)
                new_a, new_b = j+1 if x else end_a, j+1 if y else end_b
                trailing = j+1-max(new_a, new_b)
                if trailing:
                    failure = bad_pair(a1[:new_a], b1[:new_b])
                    if failure and trailing >= failure-1:
                        continue
                changed.append((a1,b1,updated,new_a,new_b))
        states = changed
    result = {(a[:end_a],b[:end_b]) for a,b,weight,end_a,end_b in states if weight==budget}
    assert len(states)==2 and result==wanted
    assert degree-len(high)-len(low)+2 >= maximum_failure
    assert CUTOFF[c]+max(2,2+c)+5 == degree
    return length, budget, maximum_failure


def certify_small(f):
    assert all(prime <= 19 for prime, _ in certify(f))


def representative(c, r):
    exponent = r+max(2,2+c)-3
    assert exponent >= 0
    polynomial = add((0,)*exponent+A, low_part(c))
    while polynomial and not polynomial[0]:
        polynomial = polynomial[1:]
    assert polynomial and abs(polynomial[-1]) == 1
    return polynomial if polynomial[-1]==1 else tuple(-v for v in polynomial)


def norm(f, traces):
    return autocorrelation(f,0)+sum(autocorrelation(f,k)*traces[k] for k in range(1,len(f)))


def exceptional(c,r,f):
    a,b,x,expected = EXCEPTIONS[c,r]
    assert multiply(a,b)==f
    certify_small(a)
    certify_small(b)
    traces = [2,x]
    while len(traces)<=max(len(a),len(b),abs(c),abs(r+c)):
        traces.append(x*traces[-1]-traces[-2])
    s = -x
    d = s-1
    delta = 1-d*d
    numerator = 2-norm(a,traces)-norm(b,traces)-d*d*delta*traces[abs(c)]+d*delta*delta*traces[abs(r+c)]
    assert numerator/s==expected<0
    return expected


def check_line(c):
    prefix_details = check_prefix(c)
    final = CUTOFF[c]
    exceptions = []
    seventh = []
    for r in range(1,final):
        f = representative(c,r)
        if (c,r) in EXCEPTIONS:
            exceptions.append((r,exceptional(c,r,f)))
        elif abs(c)==7 and r%7==0:
            reduced, remainder = divide(f,PHI7)
            assert not remainder
            certify_small(reduced)
            seventh.append(r)
        else:
            certify_small(f)
    return c,prefix_details,final,final-1,exceptions,seventh


def check_common_polynomials():
    assert multiply(AXIS,DELTA)==A
    delta = (1,0,-1)
    cube = multiply(multiply(delta,delta),delta)
    trace = (-1,-1)
    prev,cur = (2,),trace
    for k in range(1,8):
        if k>1:
            prev,cur = cur,add(multiply(trace,cur),tuple(-v for v in prev))
        f = add(add(cube,(0,0,0,0,1)),(0,0)+tuple(-v for v in multiply(delta,cur)))
        if k==1:
            assert f==(1,0,-2,1,3,-1,-1)
            certify(tuple(-v for v in f))
            low,high = Fraction(32,25),Fraction(129,100)
            assert sum(v*low**i for i,v in enumerate(f))>0
            assert sum(v*high**i for i,v in enumerate(f))<0
            t_low,t_high = Fraction(5,3),Fraction(7,4)
            assert t_low+1/t_low<1+low<1+high<t_high+1/t_high
            assert 1 < high/(high*high-1)-1/(low*t_low)
            assert low/(low*low-1)-1/(high*t_high) < t_low
        elif k==2:
            assert f==(1,0,-2,-2,2,2)
        else:
            assert sum(v*(-3)**i for i,v in enumerate(f))==-287
            assert f[-1]*(-1)**(len(f)-1)==1
            f = f if f[-1]==1 else tuple(-v for v in f)
            if k==7:
                quotient,remainder=divide(f,SEVENTH_TRACE)
                assert not remainder and len(quotient)==9
                certify(SEVENTH_TRACE)
                certify(quotient)
            else:
                certify(f)
    assert Fraction(33,49)**2*(2+2*Fraction(3,7)**2)>1
    assert Fraction(1,3)**2*(2+Fraction(81,25)*Fraction(19,5))>1
    s_low,s_high=Fraction(9,5),Fraction(181,100)
    assert s_low**3-s_low**2-2*s_low+1<0<s_high**3-s_high**2-2*s_high+1
    assert (s_high-1)**2 < Fraction(2,3)
    print('Seven common-root polynomials and seventh-root norm bounds checked',flush=True)


if __name__=='__main__':
    check_common_polynomials()
    with ProcessPoolExecutor(max_workers=4) as pool:
        lines = list(pool.map(check_line,CUTOFF))
    assert sum(count for _,_,_,count,_,_ in lines)==448
    assert sum(len(split) for _,_,_,_,split,_ in lines)==6
    assert sum(len(seventh) for _,_,_,_,_,seventh in lines)==7
    for c,(length,weight,psd),cut,count,split,seventh in lines:
        print(f'c={c:2}: prefix {length:2}, weight {weight:2}, PSD size {psd}, cutoff {cut:2}, '
              f'{count} finite checks, other splits {split}, seventh splits {seventh}')
    print('All 448 finite and fourteen infinite overlap certificates passed')
