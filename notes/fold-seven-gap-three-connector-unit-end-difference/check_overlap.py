"""Exact certificates for the three-arc connector with end phase difference ±1."""

from fractions import Fraction
from math import isqrt
from pathlib import Path
from runpy import run_path

directory = Path(__file__).resolve().parents[1] / "fold-seven-gap-palindromic-three-connector"
engine = run_path(str(directory / "check_overlap.py"))
trim, mul, add, neg, weight, norm, phis, possible_degrees = (
    engine[name] for name in (
        "trim", "multiply", "add", "negate", "square_weight", "combined_norm", "PHIS", "possible_degrees"
    )
)

C = (1, 2, 4, 4, 3, 1)
D = (1, 2, 2, 2, 1)
D_prime = (-1, 0, 1, 0, 1, 0, -1)
cutoff = 21
budget = 14


def prefix_check(high):
    target = mul(high, D_prime)
    states = [((1,), (-1,), 2)]
    for degree in range(1, cutoff):
        extended = []
        desired = target[degree] if degree < len(target) else 0
        for a, b, used in states:
            middle = sum(a[i] * b[degree-i] for i in range(1, degree))
            for next_a in range(-3, 4):
                next_b = desired - middle + next_a
                new_weight = used + next_a**2 + next_b**2
                if new_weight <= budget:
                    extended.append((a + (next_a,), b + (next_b,), new_weight))
        states = extended

    exact_pairs = set()
    for a, b, used in states:
        if mul(a, b) == target:
            assert used in (12, 14)
            exact_pairs.add((trim(a), trim(b)))
            continue
        assert used == 14
        u = len(trim(a))-1
        assert u == len(trim(b))-1 and a[u] == b[u] in (-1, 1)
        core_a, core_b = trim(a[:u]), trim(b[:u])
        assert mul(core_a, core_b) == target and weight(core_a) + weight(core_b) == 12
        combined = add(core_a, core_b)
        ell = next(i for i, coefficient in enumerate(combined) if coefficient)
        assert cutoff-ell <= u < cutoff
    low_pairs = [(a, b) for a, b in exact_pairs if weight(a)+weight(b) == 12]
    assert len(low_pairs) == 4
    for a, b in low_pairs:
        assert max(len(a),len(b)) <= 10
        combined = add(a, b)
        ell = next(i for i, coefficient in enumerate(combined) if coefficient)
        assert 1 <= ell <= 4
    same_norm = {(a,b) for a,b in exact_pairs if norm(a,b) == norm(high,D_prime)}
    assert same_norm == {(high,D_prime),(neg(D_prime),neg(high))}
    print("Prefix:", len(states), "states;", len(exact_pairs), "exact pairs;",
          len(low_pairs), "weight-12 pairs.")


def reciprocal_check():
    def quintic(d):
        return d**5 + d**4 - d**3 - 3*d**2 + 1

    assert quintic(-1) and quintic(1)
    # A monic quadratic times monic cubic must have constants v=v⁻¹.
    # The coefficients of degrees 1, 4, 3 fix x=-u, w=1-u, u²=v+1.
    possibilities = [(u, v) for v in (-1, 1) for u in range(-2, 3) if u*u == v+1]
    assert possibilities == [(0,-1)]
    assert all(v*(1-u)-u*u+v != -3 for u, v in possibilities)

    lo, hi = Fraction(1267,1000), Fraction(1269,1000)
    smaller, larger = Fraction(166,100), Fraction(168,100)
    assert quintic(lo) < 0 < quintic(hi)
    assert smaller + 1/smaller < lo + 1 < hi + 1 < larger + 1/larger

    lower = hi*hi/(hi*hi-1) - hi*larger
    upper = lo*lo/(lo*lo-1) - lo*smaller
    assert smaller**-2 < lower < upper < larger**-1
    print("Reciprocal factor check: the real-root target lies strictly between adjacent powers.")


def overlap(c):
    lo = min(-1,-c-2)
    coefficients = add((0,)*(-1-lo)+C, (0,)*(-c-2-lo)+neg(D))
    start = next(i for i, a in enumerate(coefficients) if a)
    return coefficients[start:]


def residual_check():
    primes = [p for p in range(2,1500) if all(p % k for k in range(2,isqrt(p)+1))]
    exception = -7
    bad = []
    for c in range(-35,33):
        f = overlap(c)
        assert abs(f[-1]) == 1
        degrees = set(range(1,len(f)-1))
        for prime in primes:
            data = possible_degrees(f, prime)
            if data is not None:
                degrees &= data[0]
            if not degrees or (c == exception and degrees == {5}):
                break
        if degrees:
            bad.append((c, degrees))
    assert bad == [(exception,{5})]
    left = (-1, -1, -1, 0, 1, 1)
    right = (1, 1, 2, 1, 1, 1)
    assert mul(left, neg(right)) == overlap(exception)
    print("Residuals: 67 irreducible overlaps; the remaining overlap has two quintics.")
    return left, right


def norm_obstruction(a, b):
    # Symmetric Laurent coefficients use offsets rather than monomial units.
    s = (-1, 0, -1)  # z^-1
    d = (-1, -1, -1)  # z^-1
    delta = neg(D)  # z^-2
    assert add((0,0,1),neg(mul(d,d))) == delta
    p = neg(C)  # z^-1 for r=1
    q = delta  # z^-9 for c=-7
    # Center 2 - N(a) - N(b) - pq - bar(pq) at degree -10.
    ab_norm = add(mul(a,a[::-1]),mul(b,b[::-1]))  # z^-5
    pq = mul(p,q)  # z^-10
    reflected_pq = pq[::-1]
    reflected_pq = (0,)*(21-len(reflected_pq)) + reflected_pq  # same center
    lhs = add((0,)*10+(2,),neg(add((0,)*5+ab_norm,add(pq,reflected_pq))))
    positive = (8,6,3,5,11,15,14,9,4,1)
    quotient = (*positive[:0:-1], *positive)
    assert mul(s,quotient) == lhs
    # Evaluate z^i+z^-i at z=e^(iπ/6) using the recurrence in Z[√3].
    prev, curr = (2,0), (0,1)
    constant, sqrt3 = positive[0], 0
    for coefficient in positive[1:]:
        a, b = curr
        constant += coefficient*a
        sqrt3 += coefficient*b
        prev, curr = curr, (3*b-prev[0],a-prev[1])
    assert (constant,sqrt3) == (-32,-18)
    print("Exceptional Gram norm at z=e^(iπ/6): -32 - 18 sqrt(3).")


if __name__ == "__main__":
    multiplier = mul(phis[1], phis[1])
    assert D_prime == neg(mul(multiplier,D))
    for polynomial in (C,C[::-1]):
        high = mul(multiplier,polynomial)[::-1]
        assert weight(high) + weight(D_prime) == budget
        prefix_check(high)
    reciprocal_check()
    norm_obstruction(*residual_check())
