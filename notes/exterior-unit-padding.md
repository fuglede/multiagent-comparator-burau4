# Positive unit turns in the exterior-square padding

Use the weighted exterior coordinates \((X,Y,W=tZ)\) of the
[mixed-run proof](exterior-mixed-square-runs.md). A normalized state
is polynomial with \((X(0),Y(0))\ne(0,0)\). Write \(K=HT\) for the
positive unit turn. Let \(V\) be any nonempty product of \(M\),
\(JM^{3m}J\), and \(HM^{3m+2}H\), with total weight \(N\) and leading
residual matrix \(D_0(V)\) as in that proof.

For a positive word \(U\) in \(H,Q,K\), let \(p(U)\) count each
\(Q\) and each disjoint pair of consecutive \(K\)'s within a
maximal \(K\) run. The factor \(Q^s V U\) has the following
padding counts and tested residual vectors.

| Leftmost operator of \(U\) | Leading residual tested | Available padding |
| --- | --- | --- |
| \(Q\) | \(D_0(V)(1,0)^{\mathsf T}\) | \(s+p(U)\) |
| \(H\), with at least two operators in \(U\) | \(D_0(V)(1,0)^{\mathsf T}\) | \(s+p(U)\) |
| \(K\), writing \(U=KU_0\) | \(D_0(V)(1,-1)^{\mathsf T}\) | \(s+p(U_0)+1\) |

The output state stays normalized if the tested vector has nonzero
first entry, or if the first entry is zero and \(s\ge1\).
In the first case subtract \(N\) from the padding count. In the
second subtract \(N+1\). This difference is a lower bound on the
pair valuation drop, even when it is negative. If \(U=Q^r\) or
\(U=KQ^r\), the drop from the seed exceeds this lower bound.

For a cyclic product, sum these bounds. A positive sum proves that
the product has a nonidentity Laurent matrix. A zero sum suffices
when the product can be rotated so one of the factors that exceeds
its bound on the seed acts first. Any earlier
[padded factors](exterior-padded-turns.md) may be used with their
own bounds. For instance, \(M^2K\) has bound \(-1\), and
\(MQ^2\) has bound \(1\) with a strict improvement from the
seed. Their cyclic product is therefore detected.

## The positive unit state

The scaled matrix \(C=t^2\bigwedge^2 K\) in these coordinates is
\[
 C=\begin{pmatrix}
 t^2(1-t)&-t^2(1-t)&t^3\\
 -t(1-t)&-t^2&0\\
 t&0&0
 \end{pmatrix}.
\]
Write \(a=X(0),b=[t]X,c=Y(0)\) at its input. When \(a=0\), the
first pair of \(C\) has common valuation two and its normalized
first constant is \(-c\ne0\). Its drop is zero. When \(a\ne0\),
divide by \(t\). The normalized constants are \((0,-a,a)\) and
the first linear coefficients of the three entries are
\((a-c,-b+a-c,b)\). The drop is one. In each case the resulting
state is polynomial. These statements follow from the three rows of
\(C\), including \(W=tX\) before division. In particular a state
from \(K\) with zero first constant has \(W(0)=-Y(0)\).
The two cases alternate under consecutive \(K\)'s, so each
pair contributes exactly one unit of drop.

For a final \(Q\) in action order, the first pair is rotated to
\((c,c-a)\) and the weighted third coordinate becomes \(-tX\).
If the new first constant is zero, the new \([t]W\) equals the
new second constant. For a final \(H\), the scaled operator \(F\)
sends \(W\) to \(-t^2W\). A new zero first constant requires
\(a=0\) at its input, one division by \(t\), and \(b=-c\).
The new second constant is then \(c\), while the new \([t]W\)
is minus the old \(W(0)\). The preceding operator is \(H\), \(Q\),
or \(K\), since the padding has at least two operators. Its \(W(0)\) is
zero after \(H\) or \(Q\), and \(-c\) after \(K\) in this case.
Thus \([t]W\) is zero or the new second constant, as required by
the mixed-run proof. All three positive operators have nonnegative
drop and each \(Q\) gives one unit.

## A mixed core immediately after a positive unit

Now take \(U=K U_0\), and use \(a,b,c\) at the input to this
last \(K\). If \(a=0\) the nonzero first constant survives all
primitive scaled core steps. The core has strict drop. If
\(a\ne0\), the residual starts at \((-a,a)\) and its area from
the linear coefficients above is \(2ac-a^2\).

There are two ways to control this residual. If the first primitive
step of the core in action order is square or unit, its first output
has linear coefficient \(\pm(a-c)\). If this is zero, \(a=c\)
and the input area is \(a^2\). If the first primitive step is
\(F\), the first output has linear coefficient \(c\). If this
is zero, the input area is \(-a^2\), but the first full block is
\(HM^{3m+2}H\) with incoming parameter \(\alpha=1\). Its area
increase is \(((m+2)^2+m)a^2\), leaving nonnegative area.

When the first linear coefficient survives the first primitive
step, \(Y\) and \(W\) have zero constants at that step's output.
Each further primitive step then preserves the first order of \(X\)
and keeps \(Y,W\) divisible by \(t\), by their displayed rows.
The core loses at most one at scale \(2N\), with strict drop.
In the other cases the area is nonnegative after the first full
block and stays so. The first residual constant at the end is
given up to a common signed integer factor by
\(D_0(V)(1,-1)^{\mathsf T}\). A nonzero first entry bounds the
pair loss by \(3N\), with polynomial \(W\) after normalization.
A zero first entry gives a nonzero second residual constant. The
same area inequality as before supplies the linear recovery after
one left \(Q\) at loss at most \(3N+1\). The last \(K\) has
already given one unit of drop when \(a\ne0\), yielding the
announced budget in both cases.

## Extra endpoint choices

With \(U=K U_0\), a core may start in action order with \(JM^p\)
for \(p\equiv0\pmod3\), before the middle product \(V\), which
can now be empty. In the branch \(a\ne0\), the starting residual
constants \((-a,a)\) remain opposite after \(p\) normalized
square steps. The \(J\) step sends them to a nonzero vertical
constant and its first linear coefficient vanishes. Its area is
\(a^2\). Test \(D_0(V)(0,1)^{\mathsf T}\) in the budget and add
\(p\) to \(N\), since the segment extracts \(3p+1\) degrees at
scale \(2p+1\). The branch \(a=0\) still has strict drop from
the first pivot. This uses a different starting residue class
from padding whose last operator is \(Q\) or \(H\).

For a zero tested first entry in either case with \(K\), the
core may finish in action order with \(M^n J\), \(n\equiv0\pmod3\).
This replaces the extra one in the budget by \(n+1\) and
removes the condition \(s\ge1\). Indeed the incoming vertical
residual has nonzero second constant \(w\). The normalized unit
step, after removing its first common \(t\), has first linear
coefficient \(w\) and zero constants. The following square triples
preserve that first coefficient up to sign. The extra loss is at
most \(3n+2\) at scale \(2n+1\), which gives the stated cost.
This recovery uses the vertical leading residual directly.

## Strict drop from the seed

Before \(K\), the seed after \(Q^r\) has \(W(0)=0\).
From the constant and linear matrices of \(P=t\bigwedge^2Q\)
and \(P^3\), there are three cases. For \(r=3j\), \(c=0\)
and \([t]Y=ja\) with \(a\ne0\). For \(r=3j+1\), \(a=0\).
For \(r=3j+2\), \(a=c\ne0\) and \([t](X-Y)=(-1)^j(j+1)\).
Thus the first coordinate after \(K\) has order at most two.

A first primitive square or unit retains that order, since
the nonfirst entries of its first row start in degree three or
higher. It also leaves \(Y\) of at least that order. A first
\(F\) retains a nonzero constant when one is present. For \(r=3j+2\),
it has nonzero first linear coefficient \(c\). For \(r=3j\),
writing \(X_K,Y_K\) for the normalized
positive unit output, the exact identity
\(X_K+tY_K=-tY+t^2W\) gives
\([t^2](X_K+tY_K)=-ja\). The \(F\) step negates \(X_K+tY_K\),
and its new \([t]Y\) is \(-a\). Its first quadratic coefficient
is therefore \((j+1)a\ne0\). The first following square retains
that order and gives \(Y\) at least the same order. All later
primitive steps preserve the bound on \(X\) and \(Y\), and
\(W\) stays divisible by \(t\). The same arguments apply when the
optional starting and finishing segments are present.

Consequently the scaled core loses at most two from the seed.
For the main criterion, the claimed loss bound was at least three,
and the \(K\) drop is exactly one when \(a\ne0\). When \(a=0\),
the bound is still exceeded since the loss is zero and the bound
allowed for one unit of drop from \(K\). The same strict improvement
holds for each endpoint extension whose core loss bound is at
least three. The standalone starting unit at \(p=0\) with empty
middle and no finish has loss bound two. Its tested vector is
vertical and the mandatory left \(Q\) gives strict drop from
the seed even in this case.

## Checks

Lean verifies the input area, the restored area of the weighted
block, and the two endpoint coefficient rules. The extension to
Laurent products and valuation drop is proved above. The exact
replay forces cancellation of the first pivot to check recovery
at the predicted order for a first square and a first weighted
block, and checks both extra endpoint choices.

~~~sh
python3 -B notes/exterior-unit-padding.py
lake build +Proofs.ExteriorUnitPadding
lake env leanchecker Proofs.ExteriorUnitPadding
~~~
