# Consecutive intervals with matching coupling signs

Use the [symmetric cone and the rational transfers](exterior-odd-isolated-negative.md)
at \(t=10\) and \(t=-10\). A positive incoming cost, followed by a
negative incoming cost and then a coupling of the same sign as
the negative-cost coupling, restores the symmetric cone. The
third interval can have any incoming cost.

## Signs and growth

Negate the input vector if needed so that \(U>0\). In the symmetric
cone the part of the new first coordinate independent of the
coupling lies between \(0.855U\) and \(1.145U\). The second coordinate
lies between \(0.873U\) and \(1.127U\).

The positive incoming cost has \(|r_0|\le 0.1\). The first
transfer leaves the first two coordinates \(U_1,Y_1\) positive
and gives \(Y_1\ge U_1/2\). At the negative cost,
\(|r_1Y_1|\ge 5U_1\), so \(U_2\) has the sign of \(r_1\), and
\(Y_2>0\). The large-coupling estimate preserves the cone.

When \(r_2\) has the sign of \(r_1\), the terms in the final
first coordinate reinforce one another. After orienting the
input of this step by its first coordinate, the output has
\[
U_3\ge 0.855|U_2|+|r_2Y_2|,\qquad
|Y_3|\le 1.127|U_2|,\qquad |V_3|=|r_2Y_2|.
\]
These inequalities preserve the cone and beat the last Laurent
scale. The previous two transfers each beat their scale as well.
The resulting certificate can be concatenated with any compatible
symmetric-cone certificate. [Lean proof](../Proofs/ExteriorOddAlignedPairs.lean)

## A cancellation with opposite signs

At \(t=-10\), the boundary \(b=0\) and action-ordered intervals
\((0,0),(3,0),(9,1)\) give costs \((1,-2,-2)\) and couplings
\((-1/10,-100,100)\). Lean checks that the cone input
\[
(U,Y,V)=(1,2587152369/11220877900,0)
\]
has final first coordinate zero. A proof that handles this block
between other blocks will need information beyond invariance of the
symmetric cone under the normalized product. It is permitted at
the end of a [nonpositive-cost suffix](exterior-odd-nonpositive-suffix.md).
[Exact Lean calculation](../Proofs/ExteriorOddRationalPoint.lean)

## Verification

~~~sh
lake build +Proofs.ExteriorOddAlignedPairs +Proofs.ExteriorOddNegativePoint +Proofs.ExteriorOddNonpositiveSuffix +Proofs.ExteriorOddUnequalNegative
lake env leanchecker Proofs.ExteriorOddRationalPoint
lake env leanchecker Proofs.ExteriorOddAlignedPairs
python3 scripts/tasks lint
~~~

The cyclic folding checks at both rational points compose two
blocks with action-ordered magnitudes \(1,4,7,2,6,10\) and all
run indices zero. The two equal negative-cost pairs have costs
\((-2,-2)\) and \((-3,-3)\). A further check lets the final
incoming cost be positive. The detection, rotation, and exact
cancellation theorems use only the axioms permitted by Comparator.
