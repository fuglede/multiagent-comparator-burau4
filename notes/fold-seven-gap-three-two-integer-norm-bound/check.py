"""Exact interval checks for the two cyclotomic trace products."""

from fractions import Fraction as Q
from functools import cache
from math import ceil

from sympy import Poly, Rational, Symbol, cyclotomic_poly


D = Symbol('D')
Z = Symbol('Z')
PRODUCT_1 = dict.fromkeys(range(2,7+1), 1)
PRODUCT_2 = {1:4,4:3,5:3,6:4,7:3,9:1,10:1,12:3,18:2,26:1,30:1}
DELTA_1 = Q(1,1260)
DELTA_2 = Q(1,10100)


@cache
def root_intervals(order):
    if order <= 2:
        beta = Q(-3 if order == 1 else 1)
        return [(beta,beta)]
    phi = Poly(cyclotomic_poly(order,Z),Z)
    degree = phi.degree()//2
    coefficients = list(reversed(phi.all_coeffs()))
    last, current = Poly(2,D), Poly(-1-D,D)
    trace = Poly(coefficients[degree],D)
    for j in range(1,degree+1):
        trace += coefficients[degree+j]*current
        last,current = current, Poly(-1-D,D)*current-last
    intervals = []
    for bounds,multiplicity in trace.intervals(eps=Rational(1,10**7)):
        a,b = map(Q,bounds)
        assert multiplicity == 1 and -3<=a<=b<=1
        intervals.append((a,b))
    assert len(intervals) == degree
    return intervals


def cells(interval):
    low, high = interval
    count = ceil((high-low)*4000)
    width = (high-low)/count
    for i in range(count):
        yield low+i*width, low+(i+1)*width


def upper_distance_squared(cell, root, delta):
    low,high = cell
    a,b = root
    square = max(abs(low-b),abs(high-a))**2
    linear = max(3-x-y*(x+1) for x in cell for y in root)
    assert 0 <= linear <= 8
    return square+linear*delta+delta**2


def verify_product(exponents, intervals, delta, squared_cap):
    weighted_roots = [(root,n) for order,n in exponents.items() for root in root_intervals(order)]
    tested = 0
    for interval in intervals:
        for cell in cells(interval):
            magnitude_squared = Q(1)
            for root, multiplicity in weighted_roots:
                magnitude_squared *= upper_distance_squared(cell,root,delta)**multiplicity
            assert magnitude_squared < squared_cap, (cell,float(magnitude_squared))
            tested += 1
    print('degree',sum(n for _,n in weighted_roots),'cells',tested,'squared cap',squared_cap)


def verify_radius():
    assert Q(36,35)**336 > 10000
    assert 3*DELTA_1 > Q(1,21)**2
    assert 1+Q(8,63)+Q(65,64)**2*21**3 < 10000
    assert 1+Q(2,3)+Q(25,16)*8**3 < 10000
    assert 1+Q(9,4)/DELTA_1+8*Q(97,16)**2 < 10000
    assert Q(9,4)**2/DELTA_1+Q(9,4) < 10000
    assert Q(101,100)**334 > 20


def verify_second_angles():
    assert Q(121,279) < Q(9,20)
    endpoint=Q(27,50)
    assert endpoint**2+(3+endpoint)*DELTA_2+DELTA_2**2 < Q(11,20)**2
    tested=0
    for interval in [(Q(-13,10),Q(-41,50)),(Q(41,50),Q(1))]:
        for cell in cells(interval):
            lo,hi=cell
            assert (3-lo)*DELTA_2+DELTA_2**2<Q(1,40)**2
            t_max=max(abs(lo),abs(hi))+Q(1,40)
            s_min=min(lo**2,hi**2)
            delta_squared=(1-lo+DELTA_2)**2*(max((lo+1)**2,(hi+1)**2)+4*DELTA_2+DELTA_2**2)
            assert s_min**2 > (1+t_max)**2*delta_squared, cell
            tested+=1
    print('second-class angular exclusions checked on',tested,'cells')


def main():
    verify_radius()
    verify_second_angles()
    verify_product(PRODUCT_1,[(Q(-9,4),Q(1))],DELTA_1,Q(99,100))
    verify_product(PRODUCT_2,[(Q(-3),Q(-13,10)),(Q(-41,50),Q(-27,50)),(Q(27,50),Q(41,50))],DELTA_2,Q(1,2))


if __name__=='__main__':
    main()
