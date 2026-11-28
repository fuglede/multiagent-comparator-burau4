"""Exact Laurent, factor, norm, and pole checks for the repeated simple phase."""
from fractions import Fraction
from itertools import product as cartesian

from pathlib import Path
from runpy import run_path


baseline = Path(__file__).resolve().parents[1] / "fold-seven-gap-palindromic-three-connector"
frame = run_path(str(baseline / "check_axes.py"))
arithmetic = run_path(str(baseline / "check_overlap.py"))
Laurent = frame["Laurent"]
z, middle, center = (frame[key] for key in ("z", "a1", "a2"))
one, s, d, q0, delta = (frame[key] for key in ("one", "s", "d", "q0", "delta"))
turn, connector, column = (frame[key] for key in ("T", "connector", "column"))
trim, product = arithmetic["trim"], arithmetic["multiply"]
add, negate, divide = (arithmetic[key] for key in ("add", "negate", "integer_divide"))
factor_degrees = arithmetic["possible_degrees"]


def difference(left, right):
    return add(left, negate(right))


def evaluate(poly, x):
    result = 0
    for c in reversed(poly):
        result = result*x+c
    return result


def irreducibility_witness(poly):
    assert poly[-1] in (-1,1)
    admissible = set(range(1,len(poly)-1))
    for p in (2,3,5,7,11,13,17,19,23):
        data = factor_degrees(poly,p)
        if data is not None:
            admissible.intersection_update(data[0])
        if not admissible:
            return True
    return False


def power(poly, count):
    result = one
    for _ in range(count):
        result *= poly
    return result


def z_power(exponent):
    return Laurent({(exponent, 0, 0, 0, 0): 1})

def polynomial_power(poly, count):
    result = (1,)
    for _ in range(count):
        result = product(result, poly)
    return result


def cyclotomic(order, cache):
    if order not in cache:
        remaining = (-1,)+(0,)*(order-1)+(1,)
        for divisor in range(1, order):
            if order % divisor == 0:
                remaining, residual = divide(remaining, cyclotomic(divisor, cache))
                assert not residual
        cache[order] = remaining
    return cache[order]


def check_frame():
    phase = middle*center
    first = column(connector(one,middle,one,phase,one))
    p0 = connector(*((one,)*5))[0][0]
    assert first[0] == p0 + delta*delta*(center-one)
    assert first[1] == middle*d*delta*(s+center)
    assert first[2] == q0*(d*d+power(d,3)+power(d,4)-d*delta*(one+center))
    diagonal = (one,one,z)
    matrix = turn(middle)
    reflected = [[diagonal[i]*matrix[i][j].bar()*diagonal[j].bar()
                  for j in range(3)] for i in range(3)]
    assert reflected == turn(middle.bar())
    print("Verified the three symbolic column formulas and phase inversion.")


def lag_one(poly):
    return sum(a*b for a,b in zip(poly,poly[1:]))


def check_prefixes(A, C):
    M = polynomial_power((-1,1),3)
    D, C = product(A,M),product(C,M)
    assert D[::-1] == tuple(-a for a in D) and C[::-1] == tuple(-a for a in C)
    assert len(D) == 12 and len(C) == 14 and D[-1] == C[-1] == 1
    expected = product(C,D)
    budget = sum(a*a for a in C+D)
    autocorrelation = lag_one(C)+lag_one(D)
    assert budget == 52 and autocorrelation == 21
    states = [((1,),(1,),2)]
    for i in range(1,21):
        next_states = []
        for left,right,weight in states:
            needed = expected[i]-sum(left[k]*right[i-k] for k in range(1,i))
            for a in range(-7,8):
                b = needed-a
                updated = weight+a*a+b*b
                if updated <= budget:
                    next_states.append((left+(a,),right+(b,),updated))
        states = next_states
    assert len(states) == 16
    correct = (tuple(-a for a in D),tuple(-a for a in C))
    matching = set()
    for left,right,_ in states:
        left,right = trim(left[:20]),trim(right[:20])
        assert max(len(left),len(right)) <= 15
        weight = sum(a*a for a in left+right)
        difference_at_one = abs(lag_one(left)+lag_one(right)-autocorrelation)
        if difference_at_one == 0:
            assert weight == budget
            matching.add((left,right))
        else:
            assert weight >= 50 and difference_at_one >= 7
    assert matching == {correct,correct[::-1]}
    print("Checked 16 norm prefixes. Every incorrect baseline misses lag one by at least seven.")


def factor_data():
    orders = sorted({2**a*3**b*5**c*7**d*11**e for a,b,c,d,e in cartesian(
        range(5), range(3), range(2), range(2), range(2))
        if (2**(a-1) if a else 1)*(2*3**(b-1) if b else 1)*4**c*6**d*10**e <= 10})
    cache = {}
    A = product(polynomial_power((1,1),4), polynomial_power((1,0,1),2))
    phi5,phi7 = cyclotomic(5,cache),cyclotomic(7,cache)
    C = add(product(phi5,phi7),(0,)+A)
    alternative = add(C,(0,)+A)
    assert all(divide(alternative,cyclotomic(n,cache))[1] for n in orders)
    return A,C,phi5,phi7


def norm_trace(poly):
    previous,current = (2,),(0,1)
    result = (sum(a*a for a in poly),)
    for lag in range(1,len(poly)):
        correlation = sum(a*b for a,b in zip(poly,poly[lag:]))
        result = add(result,tuple(correlation*a for a in current))
        previous,current = current,difference((0,)+current,previous)
    return result


def check_finite(A,C,phi5,phi7):
    A5,A7 = (-1,1,1),(-1,-2,1,1)
    Delta = (0,-2,-1)
    p0 = tuple(-a for a in product(A5,A7))
    previous,current = (2,),(0,1)
    for w in range(1,30):
        W = difference(C,(0,)*(w+1)+A)
        Cw = current
        previous,current = current,difference((0,)+current,previous)
        if w == 2:
            continue
        factor = None
        for j,phi,A_j in ((5,phi5,A5),(7,phi7,A7)):
            if w%j == 0:
                W,remainder = divide(W,phi)
                assert not remainder and factor is None
                factor = A_j
        assert irreducibility_witness(W), w
        if factor is None:
            assert abs(evaluate(W,1)) == 35
            continue
        witness = None
        for i in range(1,400):
            X = Fraction(-i,200)
            fixed_norm = evaluate(factor,X)**2
            if fixed_norm == 0:
                continue
            fixed = evaluate(p0,X)
            delta_squared = evaluate(Delta,X)**2
            overlap_norm = fixed**2+delta_squared*(delta_squared-fixed)*(2-evaluate(Cw,X))
            if fixed_norm+overlap_norm/fixed_norm > 2:
                witness = X
                break
        assert witness is not None, w
    print("Checked all 28 finite factor and norm cases other than difference two.")


def laurent_interval(poly, lo, hi):
    bounds = [sorted((c*lo**p[0],c*hi**p[0])) for p,c in poly.terms.items()]
    assert all(p[1:] == (0,)*4 for p in poly.terms)
    return sum(bounds[0] for bounds in bounds),sum(bounds[1] for bounds in bounds)


def check_gap_two(A,C):
    f,g = (1,1,2,2,1),(1,2,3,2,0,-1,-1,-1)
    W = difference(C,(0,0,0)+A)
    assert product(f,g) == W and evaluate(f,1) == 7 and evaluate(g,1) == 5
    assert factor_degrees(f,2)[1] == [4] and factor_degrees(g,2)[1] == [7]
    X = (0,1)
    R = (-1,-2,-3,-4,-8,-3,2,1)
    norm_f,norm_g = norm_trace(f),norm_trace(g)
    assert difference((1,),product(norm_f,norm_g)) == product(
        product(X,(2,1)),product(polynomial_power((1,1),2),R))
    gamma_trace = (1,2,1,-1)
    assert difference((2,),add(norm_f,norm_g)) == product(
        (0,-1),product(product((2,1),polynomial_power((1,1),2)),gamma_trace))
    assert norm_trace((1,-1,0,-1)) == gamma_trace

    lo,hi = Fraction(1261481,10**6),Fraction(1261482,10**6)
    assert evaluate(R,lo+1/lo)<0<evaluate(R,hi+1/hi)
    x2 = sum((z_power(5-i)*Laurent.constant(c) for i,c in enumerate(g)),Laurent.constant(0))
    U = d*delta*(s+z_power(2))
    V = q0*(d*d+power(d,3)+power(d,4)-d*delta*(one+z_power(2)))
    numerator = -(one-x2.norm())*V
    common_denominator = d*q0*x2.bar()*U.bar()
    gamma = one-z-z_power(3)
    lower,upper = laurent_interval(numerator,lo,hi)
    for candidate,k in ((gamma,7),(gamma.bar(),16)):
        left,right = laurent_interval(common_denominator*candidate,lo,hi)
        assert left*right > 0
        quotients = [n/d for n,d in cartesian((lower,upper),(left,right))]
        assert hi**k < min(quotients) <= max(quotients) < lo**(k+1)
    print("Checked the distance-two factorization, third-coordinate norm, and both exact pole intervals.")


if __name__ == "__main__":
    check_frame()
    A,C,phi5,phi7 = factor_data()
    check_prefixes(A,C)
    check_finite(A,C,phi5,phi7)
    check_gap_two(A,C)
