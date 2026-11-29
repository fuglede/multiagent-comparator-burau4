# First-order constraints for odd negative unit runs

Use the [odd-run intervals](exterior-odd-unit-jets.md).
An interval has a positive turn of magnitude $b+1$ followed
by $2k+1$ negative units. The interval index in the earlier
first-order formulas is $a=b-1$.

## From the Laurent product to the integer coordinates

Evaluate the original turn matrices at $t=-1+\epsilon$ in
$\mathbb Z[\epsilon]/(\epsilon^2)$. Use four times the
moving basis from the [first-order calculation](exterior-odd-unit-jets.md),
including the primal coordinate change whose columns are
$(1,0,0)$, $(0,t,t)$, and $(0,t^2,0)$.
The scaled inverse multiplied by this basis is $16I$.
Thus the intertwining equation can be cancelled over the
integer dual numbers.

The Lean calculation checks the first matrix $H$, the
magnitude-one positive block $K$, and the three products
$KJ$, $KJ^3$, and $J^4$, where $J$ is the negative unit
matrix. It then uses matrix multiplication to obtain
the two interval formulas for arbitrary $b$ and $k$.
The six coordinates compose as in the earlier calculation.
The identity matrix forces them to equal the empty
product coordinates $(1,0,0,0,0,0)$.
[Lean matrix specialization](../Proofs/ExteriorOddJetMatrices.lean)

Every nonempty list with all $k$ even has a nonzero count
at $t=-1$. If all $k$ are odd, the count stays zero and the
scalar first-order coordinate is $\sum_i (k_i+1)>0$.
Both certificates allow arbitrary positive magnitudes,
including repeated magnitudes and jumps of any size.

## Alternating run parities

In action order let each pair consist of an interval with
$k=2p_i$ followed by one with $k=2q_i+1$. Write $D_i$ for the
positive magnitude in the first interval minus the positive
magnitude in the second. Define
\[
w_i=2(p_i+q_i)+3.
\]
Two consecutive pairs form a block. Starting from the empty
product, the orientation and count at each block boundary
are 1 and 0. If $h,\kappa,L_d$ are the height, scalar, and
upper count coordinates from the earlier calculation, a
block with first pair $i$ and second pair $j$ changes them by
\[
\begin{aligned}
\Delta h &= D_i-D_j,\\
\Delta(\kappa+h) &= w_i+w_j-D_i-D_j,\\
\Delta(2L_d+3\kappa) &= 12(q_j-q_i).
\end{aligned}
\]
These expressions add over any number of blocks. Therefore
a kernel product in this family must satisfy
\[
\sum_{\text{blocks }(i,j)}(D_i-D_j)=0,\qquad
\sum_i D_i=\sum_i w_i,\qquad
\sum_{\text{blocks }(i,j)}(q_j-q_i)=0 .
\]
The middle equation rules out any nonempty list in which
each $D_i\le2$, since each $w_i\ge3$. The cross-pair
changes in magnitude are arbitrary. The last equation
can detect products for which the constant matrix and
scalar first-order coordinate both vanish.

All three sums transfer to a cyclic folding word from any
rotation of the associated signed turn list.
[Lean constraints and cyclic transfer](../Proofs/ExteriorOddJetConstraints.lean)

The smoke checks apply the cyclic theorems to two words.
The first has positive magnitudes $5,1,1$ and $k=0$
throughout. The second has four even–odd pairs with
positive magnitudes $(5,1)$ in action order, $p_i=0$,
and $q_i=(0,1,0,1)$. Its constant specialization is the
identity and $\kappa=0$, while $L_d=12$.

## Verification

~~~sh
lake build +Proofs.ExteriorOddJetConstraints
lake env leanchecker Proofs.ExteriorOddJetMatrices
lake env leanchecker Proofs.ExteriorOddJetConstraints
python3 scripts/tasks lint
~~~

The kernel replays and axiom audits passed. The exported
criteria use only the challenge's three permitted axioms.
