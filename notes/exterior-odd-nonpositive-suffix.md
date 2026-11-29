# Unrestricted nonpositive-cost suffixes

Set \(x=1/10\) and specialize at \(t=10\) or \(t=-10\).
Use the normalized transfer coordinates \((U,Y,V)\) and set
\(n=\max(|U|,|Y|)\). The cone for a nonpositive run is
\(n>0\) and \(|V|\le 5n\). It contains the symmetric cone of the
[isolated negative-cost certificates](exterior-odd-isolated-negative.md).

## The transfer estimate

Write \(r\) for the incoming coupling and primes for the output.
The row estimates in the two specializations give
\[
\begin{aligned}
|U'-rY|&\le (9/8)|U|+(1/100)|V|,\\
|Y'|&\ge (7/8)|U|-(1/1000)|V|,\\
V'&=rY.
\end{aligned}
\]
A nonpositive cost gives \(|r|\ge 1\). If \(|U|\ge n/2\), the second
inequality gives \(|Y'|\ge 0.4325n\). Otherwise \(|Y|=n\) and the
first inequality gives \(|U'|\ge 0.3875n\). In both cases the output
norm \(n'\) is at least \((3/8)n\), so it strictly exceeds the
Laurent scale \(x^{2k+1}n\) for every run index \(k\). The exact
third-coordinate equation gives \(|V'|\le n'+1.175n\le 5n'\).

## Closing the cycle

Any symmetric-cone certificate can supply the initial intervals.
The nonpositive run preserves its own cone and strictly beats its
Laurent scale at every step. If the entire closed interval product
were the identity, the corresponding rational transfer would be the
scalar matrix of precisely that scale in absolute value. Evaluating
on the first basis vector contradicts the product estimate. Rotation
gives the corresponding nonidentity theorem for alternating signed
syllables. [Lean proof](../Proofs/ExteriorOddNonpositiveSuffix.lean)

This covers closed profiles whose positive costs form a single
block, and allows a terminal nonpositive run after any compatible
combination of the existing symmetric-cone certificates.

## Verification

~~~sh
lake build +Proofs.ExteriorOddNonpositiveSuffix +Proofs.ExteriorOddNegativePoint
lake env leanchecker Proofs.ExteriorOddRationalPoint
lake env leanchecker Proofs.ExteriorOddNonpositiveSuffix
python3 scripts/tasks lint
~~~

The cyclic folding checks passed at both rational points. One
word uses action-ordered magnitudes \(7,10,4,1,4,1,7,10\) and run
indices \(1,0,0,1,0,1,1,0\). It ends with two costs \((-2,-2)\)
and couplings \(100,-100\) at \(t=-10\). An exact Lean calculation
gives the first-order coordinates of the identity at \(t=-1\).
Another word has costs \((15,-1,0,-2,0,-3,-2)\). The exported
detection theorems use only the three axioms permitted by Comparator.
