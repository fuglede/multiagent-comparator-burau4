# Zero incoming costs between two positive costs

Use the [rational boundary transfer](exterior-odd-negative-point.md)
at \(t=-10\). In action order group an interval of incoming
cost zero with its predecessor and successor, each of which
must have incoming cost at least two. The three intervals
form a disjoint block. These blocks can be composed with the
[positive intervals and positive–negative pairs](exterior-odd-isolated-negative.md)
in any order with matching boundary states.

## Sharper coefficient bounds at the negative point

Set \(z=-1/10\). For a normalized row \((a,b)\), the update
multiplies \(a-b\) by \(z^3\) and adds \((a-b)(z-z^2)\) to
the second entry. Thus for any center \(c\) the quantity
\[
|b-c|+|a-b|
\]
cannot increase. Use \(c=221/200\). At the first update both
rows have deviation at most \(7/1000\). The initial first
entries also satisfy the resulting bounds. Therefore for all
odd runs,
\[
1.098 \le \eta,\xi \le 1.112 .
\]

## The three-interval estimate

Write the transfer as \((U',Y',V')=(\eta U+rY-c_1V,\,
\xi U+g_1 V,\,rY)\). The signed coefficients satisfy
\(|c_1|\le1/100\) and \(|g_1|\le1/1000\). The first and
third intervals have \(|r|\le1/100\), and the middle has
\(|r|=1\).

Normalize the input sign to have \(U>0\), with
\(|Y|,|V|\le2U\). The first interval gives
\[
1.058U\le U_1\le1.152U,\qquad
|Y_1|\le1.114U,\qquad |V_1|\le0.02U.
\]
It follows that the middle interval satisfies
\[
U_2\ge0.047U,\qquad |Y_2|\le1.29U,\qquad |V_2|\le1.12U.
\]
After the final interval, \(U_3\ge1.098U_2-0.0241U\).
Thus \(U_3\ge0.027U\). The upper bound for \(|Y_3|\) is
\(1.112U_2+0.00112U\), which is at most \(2U_3\) by the
lower bound for \(U_2\). Also \(|V_3|\le0.0129U\le2U_3\).
The result preserves the symmetric cone and beats the
Laurent scale, whose magnitude is at most \(10^{-3}\)
for a block of three intervals.

Lean verifies the bounds, the composition of arbitrary
certified blocks, and the cyclic transfer. The boundary
frames cancel at a closed profile. The resulting gain
on \((1,0,0)\) rules out identity.
[Lean proof](../Proofs/ExteriorOddZeroTriples.lean)

The boundary smoke check has a block of incoming costs
\((2,0,2)\). A second cyclic example has eight intervals
with action-ordered magnitudes \(10,4,7,1,14,8,11,5\)
and run indices \(4,1,2,1,4,1,2,1\). The rise from 1 to 14
has zero cost, and the two adjacent costs are both 10.
The first-order coordinates at \(t=-1\) agree with those
of the identity.

## Verification

~~~sh
lake build +Proofs.ExteriorOddZeroTriples
lake env leanchecker Proofs.ExteriorOddRationalPoint
lake env leanchecker Proofs.ExteriorOddIsolatedNegative
lake env leanchecker Proofs.ExteriorOddZeroTriples
python3 scripts/tasks lint
~~~

The kernel replays and both cyclic smoke checks passed.
The exported bounds and detection theorems use only the
challenge's permitted axioms.
