"""Symbolic Laurent identities with adjacent outer phases in the three-arc connector."""

from pathlib import Path
from runpy import run_path


directory = Path(__file__).resolve().parents[1] / "fold-seven-gap-palindromic-three-connector"
engine = run_path(str(directory / "check_axes.py"))
one, z, a3, a2, c1, c2 = (engine[name] for name in ("one", "z", "a1", "a2", "c1", "c2"))
s, d, q0, delta, S, T = (engine[name] for name in ("s", "d", "q0", "delta", "S", "T"))
connector, column, pairing, product, reflection = (
    engine[name] for name in ("connector", "column", "pairing", "product", "reflection")
)
Qinverse = connector(c2, c1)
u = column(Qinverse)
q = u[0].bar()
g = one - q.norm()
n = (engine["zero"], s * u[2].bar(), -u[1].bar())

for difference in (z, z.bar()):
    a1 = a3 * difference
    p = d*d - d*delta*difference
    P = connector(a1, a2, a3)
    assert column(P) == (
        p, delta*a2*a3.bar(), d*q0*a3.bar()*(d+difference.bar())
    )
    assert one-p.norm()-q.norm() == d*d*delta*q0.norm()
    assert one-p.norm() == delta*(one-d*d*d)

    beta = c1 * difference
    x = (one, -d, -q0*beta.bar())
    eta = -s*d*q0*q0*c1.bar()
    if difference == z.bar():
        eta = eta*z.bar()
    assert pairing(n,x) == eta
    assert pairing(u,x) == q-p.bar()
    assert eta.norm() == s*(one-p.norm()-q.norm())
    assert g*x[1] == d*(pairing(u,x)-q-eta*q0.bar()*c1)
    G = reflection(x)
    assert G == product(product(T(beta),S),T(beta))
    assert column(product(product(T(beta),G),Qinverse)) == column(connector(beta,c2,c1))

H = d*d*d*d*d + d*d*d*d - d*d*d - (one+one+one)*d*d + one
assert p.norm()-delta.norm() == -H
print("Verified both adjacent-phase axis identities and the reciprocal-factor quintic.")
