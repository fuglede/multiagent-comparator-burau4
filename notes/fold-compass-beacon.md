# Arbitrary pairs of conjugates of the basic commutator

**Lean-verified.** Import [`Proofs.CompassBeaconRigidity`](../Proofs/CompassBeaconRigidity.lean)
and use `Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon`.
In the [folding basis](fold-to-free-group.md) \(a,b\), write \(W=\rho\circ\mathrm{foldFree}\),
\(c=ab^{-1}a^{-1}b\), and \(C_x=xcx^{-1}\) (`square x`).
The address of \(x\) is its pair of signed exponent sums.
The Laurent matrices \(X\) use \(z=-t\). Equality in this frame
is equivalent to equality under \(W\) by [`rho_eq`](../Proofs/CompassVertexTransport.lean).

## Statements

* [`free_iff`](../Proofs/CompassBeaconFree.lean) proves that \(W(C_x),W(C_y)\)
  freely generate if and only if they differ. This holds for any two
  different addresses by [`cells`](../Proofs/CompassBeaconCells.lean).
  In particular the two inverse images exhibited by `generators`
  from the [width-four classification](fold-compass-width-four.md) freely generate.
* For \(r:\{\text{false},\text{true}\}\to F_2\), let \(U\) send
  the two letters to \(C_{r(d)}\), with distinct images under \(W\).
  [`power_rigidity`](../Proofs/CompassBeaconRigidity.lean) proves that
  if \(W(U(g))=W(C_z^m)\) with \(m\ne0\), there are a letter \(d\) and a word \(w\)
  such that
  \[
     g=w d^m w^{-1},\qquad W(C_z)=W(C_{U(w)r(d)}),\qquad
     \mathrm{address}(z)=\mathrm{address}(r(d)).
  \]
  Thus meeting a peripheral cyclic subgroup nontrivially already gives
  the entire cyclic subgroup, and identifies it up to conjugacy inside the pair.
  All exponents, conjugators and word lengths are unrestricted.

## Two forms and the switching rule

Put \(S=-z-z^{-1}\), \(D=1+S\), \(p_x=X(x)(0,S,1)^t\),
\(L_x=(0,1,1)X(x^{-1})\), \(f_{xy}=L_xp_y\).
[`split_square`](../Proofs/CompassBeaconPlane.lean) gives
\[
           X(C_x)=z^{-2}I+(1+z)(z^{-1}-z^2)p_x L_x .
\]
Here \(f_{xx}=D\), \(f_{yx}=\overline{f_{xy}}\) under \(z\mapsto z^{-1}\),
and \(f_{xy}(1)=-1\).
The symmetric minor \(M=D^2-f_{xy}f_{yx}\) is nonzero for distinct images.
Indeed vanishing gives trace three on their quotient, hence equality by
[`minor_ne`](../Proofs/CompassBeaconTrace.lean).
Let \(a,b,d\) now denote the highest degrees of \(f_{xy},f_{yx},M\).
Then \(a+b,d\ge0\) and \(|d-a-b|\le2\).

In frame \(x,y\), read a vector \(v\) using \(A=L_xv\) and
\(B=D L_yv-f_{yx}A\). Applying \(X(C_x^k)\) scales these by
\(z^{4k}\) and \(z^{-2k}\) respectively.
Switching frames changes them by
\[
              D A'=B+f_{yx}A,\qquad
              D B'=MA-f_{xy}B .
\]
Call a vector ready if both reads are nonzero and \(j-i\) is within
two of \(b\), where \(i=\deg A\), \(j=\deg B\).
Every nonzero power moves a ready vector outside that interval.
The two sums then each have a unique leading term, and the new
difference is \(a\) or \(d-b\), again ready. The starting vector
\(p_y\) has reads \(f_{xy},M\), while \(p_x\) has zero second read.
[`Head.detect`](../Proofs/CompassBeaconWords.lean) uses these tests to
distinguish the result of any reduced word from its starting vector.

## Why mixed circuits cannot represent a single power

The first moment at one gives a signed weight \(k\) additive on
products of conjugate powers ([`Weight`](../Proofs/CompassBeaconWeight.lean)).
The height \(H=2i+b\) tracks degrees in alternating frames.
There are two cases by [`Edge.divide`](../Proofs/CompassBeaconDivide.lean).
The key congruence \(f_{xy}=1\bmod S\) follows by transporting the
pole modulo \(S\). At width at most two, shift the lowest degree to zero.
Evaluation at one and the two independent residues at a fourth root
leave just \(-1\) and \(zD\). The latter forces \(M=0\).

* At width \(a+b>2\), \(d=a+b\). Each step from either exact
  difference above gains at least two in \(H\) and strictly more
  than \(8k\) for the signed exponent \(k\) of the step.
* At width zero the links are \(-z^a,-z^b\) and \(M=D^2-1\).
  Keep the ratio \(l\) of the next coefficient of \(A\) to its leading
  coefficient. These ratios stay integral. The corresponding ratio of
  \(B\) equals \(l\) when \(j-i=b\), and \(l-2\) when \(j-i=b+2\).
  After applying a nonzero power the losing terms in the two switching
  sums miss both highest coefficients. Dividing by \(D\) adds one to
  the winning ratio. Thus \(H\) gains at least two and \(H+2l\) gains
  at least \(8k\), with equality only if \(l\) increases by one.
  See [`Jet.move`](../Proofs/CompassBeaconJetStep.lean).

Take \(l=0\) throughout the wide case. Iterate an alternating circuit
twice starting at \(p_y\). If its matrix is that of a single power
of positive weight \(m\), the three successive first reads satisfy
\[
            A_2=(z^{4m}+z^{-2m})A_1-z^{2m}A_0 .
\]
Since degrees did not decrease, \(A_2\) has the same leading two
coefficients as \(z^{4m}A_1\). On the second circuit \(H+2l\) therefore
gains exactly \(8m\) with \(l\) unchanged, impossible for a nonempty
circuit. The empty circuit has weight zero. Invert for negative \(m\).
[`Chain.excludes`](../Proofs/CompassBeaconExclude.lean) formalizes this argument.
[`Chain.internal_power`](../Proofs/CompassBeaconConjugate.lean) strips
the ends of any alternating product until a circuit or a single power
remains. Freeness recovers the word, and unique roots recover the matrix
of its conjugated generator.

The modules were checked individually with Lean and replayed with
`leanchecker`. The main axiom audits reported only `propext`,
`Classical.choice` and `Quot.sound`. This controls every pair.
It leaves arbitrary products on larger families open and does not
settle either target of `Challenge.lean`. No Comparator run was made.
