"""Exact rational constants in the angular reciprocal-factor proof."""

from fractions import Fraction as Q


def log_bounds_unit_argument(x):
    """Rational bounds for log(x) when 1 <= x <= 2."""
    assert 1 <= x <= 2
    u = (x-1)/(x+1)
    count = 24
    lower = 2*sum((u**(2*j+1)/Q(2*j+1) for j in range(count)), Q(0))
    remainder = 2*u**(2*count+1)/(Q(2*count+1)*(1-u*u))
    return lower, lower+remainder


def log_bounds(x):
    """Reduce the argument by powers of two before summing the series."""
    x = Q(x)
    assert x >= 1
    doublings = 0
    while x > 2:
        x /= 2
        doublings += 1
    a,b = log_bounds_unit_argument(x)
    c,d = log_bounds_unit_argument(Q(2))
    return a+doublings*c, b+doublings*d


cap = 2**26
height = Q(5,cap-6)
assert log_bounds(3)[0] > Q(109,100)
assert log_bounds(Q(109,100))[0] > Q(1,12)
assert log_bounds(31)[1] < Q(7,2)
assert log_bounds(30000)[0] > 10
assert log_bounds(30000)[1] < Q(21,2)
assert log_bounds(10)[0] > Q(23,10)
assert Q(1,4*31)*Q(1,42)**3 > height
assert Q(1,4*30000)*Q(23,105)**3 > height
assert log_bounds(Q(3,2))[0]/2 > height

T = 8192
assert log_bounds(T)[1] < Q(91,10)
assert Q(T,29999) < Q(2,7) < log_bounds(Q(4,3))[0]
for width, split in ((Q(3,25),17),(Q(1,5),10)):
    a, b = width/6, Q(2,3)/width
    assert a*a*split*(split+1)/2 + b*b/Q(2*split*split) < Q(1,8)
    assert a*split*(split+1)/2 + b*Q(91,10) < 54
    assert 2*b <= Q(100,9)

energy = 2*height + Q(1,2*29999) + Q(21,60000)
assert 4*energy*Q(4,3)*Q(1,8) < Q(2,125)**2
assert Q(21,1100) > Q(2,125) + Q(100,9*T) + (216+512)*height
assert 2*Q(3,25) + Q(2,255) < Q(1,4)
assert Q(1,5)**2 + Q(2,255) < Q(1,20)

v = Q(1,4)
assert ((1-v*v)**3-v**4)/(1+v*v)-v**3 > Q(3,4)
assert (v**4+(1+v*v)**3)/(1-v*v)+v*v < Q(27,20)
assert 16*Q(3,4)**4 > Q(27,20)**5

low, high, e = Q(19,20), Q(21,20), Q(41,400)
assert e == (high-1)*(high+1)
U = high+e**3/low**3+e
L = low**2-e**3/low**2-e
assert L > 0 and U**4*e < L**5

print("Degree, sector mass, and opposite phase-ratio bounds passed exactly.")
