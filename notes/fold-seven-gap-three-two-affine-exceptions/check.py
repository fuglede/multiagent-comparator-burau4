"""Exact coefficient and local inequality checks for the finite-line reduction."""

from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path


helper = Path(__file__).resolve().parents[1] / "fold-seven-gap-palindromic-three-connector" / "check_overlap.py"
engine = run_path(str(helper))
mul, weight, phis = (engine[k] for k in ("multiply", "square_weight", "PHIS"))

phi1_square = mul(phis[1], phis[1])
delta = mul(mul(phis[2], phis[2]), phis[4])
blocks = (mul(phi1_square, delta), mul(phi1_square, mul(phis[3], delta)),
          mul(phi1_square, mul(phis[3], phis[3])))
assert tuple(map(weight, blocks)) == (4,10,6)
assert sum(abs(c) for block in blocks for c in block) == 16
assert 10 < Q(16,5)**2 and 6 < Q(5,2)**2 and 2+Q(16,5)+Q(5,2) < 8

# D^3-2D^2-D+1 has positive coefficients in D-9/4.
lower = Q(9,4)
assert all(c > 0 for c in (
    lower**3-2*lower**2-lower+1, 3*lower**2-4*lower-1, 3*lower-2, 1
))
assert 2 > Q(5,4)**2

seventh_cubic = lambda v: v**3+v**2-2*v-1
assert seventh_cubic(Q(-1,2)) > 0 > seventh_cubic(Q(-11,25))
assert seventh_cubic(Q(-181,100)) < 0 < seventh_cubic(Q(-9,5))
assert Q(429,625)**2*(2+Q(8,49)) > 1
assert Q(34,100)**2*(2+Q(121,49)*Q(19,5)) > 1
assert Q(13,10)*14 > 2+11
assert 7*(1-Q(14,25)) > 2

print("The overlap coefficient budget and both seventh-root norm bounds pass exactly.")
