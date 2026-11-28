"""Exact Laurent identities for the palindromic four-arc connector."""
from pathlib import Path
from runpy import run_path


baseline = Path(__file__).resolve().parents[1] / "fold-seven-gap-palindromic-three-connector"
frame = run_path(str(baseline / "check_axes.py"))
Laurent = frame["Laurent"]
z, middle, lone = (frame[name] for name in ("z", "a1", "a2"))
zero, one, two = (frame[name] for name in ("zero", "one", "two"))
s, d, q0, delta = (frame[name] for name in ("s", "d", "q0", "delta"))
S, T = frame["S"], frame["T"]
connector, column = frame["connector"], frame["column"]


def z_power(exponent):
    return Laurent({(exponent, 0, 0, 0, 0): 1})


def geometric(length):
    return sum((z_power(i) for i in range(length)), zero)


def apply(matrix, vector):
    return tuple(sum((x*y for x, y in zip(row, vector)), zero) for row in matrix)


def check_frame():
    q_axis = (-lone*q0.bar(), zero, one)
    assert column(connector(lone)) == (d, zero, q0*lone.bar())
    assert q_axis[0].norm() == one-d
    s_axis = (one, -one, zero)
    axis = apply(S, apply(T(one), apply(S, apply(T(middle), s_axis))))
    assert axis[0] == d-delta*middle.bar()
    assert connector(one, middle, middle, one)[0][0] == one-axis[0].norm()

    X = z+z.bar()
    A5, A7 = z_power(-2)*geometric(5), z_power(-3)*geometric(7)
    assert d-delta == A5
    assert d+delta == -(X*X+Laurent.constant(3)*X+one)
    assert d-delta*z == one+z+two*z_power(2)+z_power(3)
    assert A5*A5-(one-d) == (X+one)*A7
    x3 = d*q0*(X-one)*lone.bar()
    assert x3 == -z_power(-2)*geometric(6)*lone.bar()
    assert d*A7+s*q0.bar()*lone*x3 == -d
    assert column(connector(one, one, one, one)) == (
        one-z_power(-4)*geometric(5)*geometric(5),
        one-z_power(-3)*geometric(4)*geometric(4),
        z_power(-3)*geometric(5)*geometric(4),
    )
    critical = two*z_power(4)-geometric(5)*geometric(5)
    assert min(p[0] for p in critical.terms) == 0
    assert max(p[0] for p in critical.terms) == 8
    assert critical.terms[(0,)*5] == -1 and sum(critical.terms.values()) == -23
    print("Verified both connector axes, the overlap, and the zero-gap pole data.")


def check_diagonal():
    variables = (Laurent({tuple(int(i == j) for i in range(6)): 1}) for j in range(6))
    a, a_bar, b, b_bar, c, c_bar = variables
    unit = Laurent({(0,)*6: 1})
    twice = unit+unit
    expanded = -a*(a_bar-(twice*a_bar+b_bar*c_bar)+c_bar*(a_bar*c+twice*b_bar))
    assert expanded == a*a_bar*(unit-c*c_bar)-a*b_bar*c_bar
    E, F, N = a, b, c
    L = twice-twice*E-F+E*N
    assert L*F-(unit-E)*(unit-E) == E*F*N-(E+F-unit)*(E+F-unit)
    print("Verified the general diagonal and norm-product identities.")


if __name__ == "__main__":
    check_frame()
    check_diagonal()
