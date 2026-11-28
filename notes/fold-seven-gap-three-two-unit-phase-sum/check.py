"""Exact factor certificates for connector phase sums of one in absolute value."""

from pathlib import Path
from runpy import run_path


overlap = Path(__file__).resolve().parents[1] / "fold-seven-gap-palindromic-three-connector" / "check_overlap.py"
engine = run_path(str(overlap))
add, mul, neg, trim, norm, weight, div, possible_degrees, phis = (
    engine[name] for name in (
        "add", "multiply", "negate", "trim", "combined_norm", "square_weight",
        "integer_divide", "possible_degrees", "PHIS"
    )
)

C = mul(mul(mul(phis[2], phis[2]), phis[2]), phis[4])
D = mul(phis[3], phis[3])


def prefix_check():
    high = mul(phis[1], C)[::-1]
    low = neg(mul(phis[1], D))
    target = mul(high, low)
    budget = weight(high) + weight(low)
    assert budget == 18 and high[0] == low[0] == 1
    pairs = [((1,), (1,), 2)]
    for degree in range(1, 9):
        extended = []
        coefficient = target[degree] if degree < len(target) else 0
        for a, b, used in pairs:
            cross = sum(a[i]*b[degree-i] for i in range(1, degree))
            for x in range(-4, 5):
                y = coefficient - cross - x
                next_weight = used + x*x + y*y
                if next_weight <= budget:
                    extended.append((a + (x,), b + (y,), next_weight))
        pairs = extended
    assert len(pairs) == 4
    assert all(mul(a, b) == target and used == budget for a, b, used in pairs)
    same_norm = {(trim(a), trim(b)) for a, b, _ in pairs if norm(a,b) == norm(high,low)}
    assert same_norm == {(high, low), (low, high)}
    print("Four length-nine pairs exhaust the weight; only the original or reversed norm matches.")


def reciprocal_check():
    # In d, d^4-(1-d)(1-d^2)^2 = (d^2+d-1)(d^3-d^2+1).
    assert mul((-1, 1, 1), (1, 0, -1, 1)) == (-1, 1, 2, -2, 0, 1)
    degree_five_candidate = add((0,0) + C, neg(D))
    assert div(degree_five_candidate, phis[5])[1] == (0, -2, -4, -2)
    print("The only possible root-of-unity order is five and its required residue fails.")


def finite_check():
    for r in range(11):
        f = add((0,)*r + C, neg(D))
        f = f[next(i for i,a in enumerate(f) if a):]
        assert f[-1] == 1
        remaining = set(range(1, len(f)-1))
        for p in (2, 3, 5):
            data = possible_degrees(f, p)
            if data is not None:
                remaining &= data[0]
        assert not remaining, (r, remaining)
    print("All eleven residual phase parameters are irreducible after Laurent units are removed.")


if __name__ == "__main__":
    prefix_check()
    reciprocal_check()
    finite_check()
