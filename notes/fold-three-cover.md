# A mod-three cover obstruction from two Laurent coefficients

**Lean-verified.** Write \(F=F(a,b)\) for the free folding group, and let
\(K=\ker(F\to(\mathbb Z/3)^2)\) be the kernel of the two exponent sums
modulo three. [CubeKernel](../Proofs/CubeKernel.lean) proves

\[
 \rho(\mathrm{foldFree}(w))=I\quad\Longrightarrow\quad w\in[K,K].
\]

The theorem is `Burau4.ThreeCover.mem_commutator_of_rho_eq_one`.
Geometrically, a kernel word lifts to a loop in the three-by-three
periodic grid and crosses each directed edge as often as its reverse.
The formal statement uses subgroup membership.

[CubeFilter](../Proofs/CubeFilter.lean) combines this with the
[parity cover](fold-even-jet.md) and the [occurrence bounds](fold-turn-mass.md).
For every nontrivial kernel braid, `kernel_braid` produces the unique free
folding word. After any finite sequence of the repository's Nielsen moves
the reduced word must still be in both cover commutators and use each
generator at least fourteen times. `faithful_iff_eligible` reduces the
challenge to these candidates. Whether one of them has identity Laurent
matrix is open.

The [quaternion cover](fold-quaternion-cover.md) adds an obstruction
that detects some words invisible in the homology of every abelian
cover. [Word equations](fold-rigidity.md) give further restrictions
on a shortest kernel word.

## A walk through three rows

Put \(t=-z\), \(P=1+z+z^{-1}\), \(s=1-P\), and \(q=1+z\). In the
[normalized frame](../Proofs/NormalizedReflectionFrame.lean) the generators are

\[
 A=\operatorname{diag}(z^{-1},z,1),\qquad
 B=\begin{pmatrix}
 0&-P&s(1+z^{-1})\\1&0&0\\0&q&P
 \end{pmatrix}.
\]

When \(z\) is a primitive cube root of unity the terms containing \(P\) disappear.
More precisely, take \(d=(1,1,q)\), with indices starting at zero.
Follow a row from left to right in a product. Reading \(a\) adds the
current component of \((-1,1,0)\) to its weight. Reading \(b\) decreases
the row index by one modulo three. Inverse letters undo these operations.
This is the semidirect product `CubeWalk.walk` in
[CubeWalk](../Proofs/CubeWalk.lean).

If a row starts at \(i\), ends at \(j\), and acquires weight \(n\), the
twisted matrix \(X\) satisfies

\[
 X_{ij}d_j=z^n d_i+P^2 f,\qquad
 P\mid X_{ik}\ (k\ne j),\qquad P\mid X_{kj}\ (k\ne i).
\]

For \(B\) this uses \(s(1+z^{-1})q=1-P^2\). For a product, any
contribution to the distinguished entry that misses the intermediate
index must miss it in both factors, so it has two factors of \(P\).
This gives an induction without division by \(q\).

If \(w\in K\), every row ends where it started. When \(X=I\), the
first two rows give \(1\equiv z^n\bmod P^2\). To recover the full
integer \(n\), evaluate in the dual numbers over
\(\mathbb Z[\omega]\), where \(\omega^2+\omega+1=0\), at
\(z=\omega(1+\varepsilon)\). The square \(P^2\) maps to zero.
The monomial maps to \(\omega^n(1+n\varepsilon)\), so \(n=0\).
[CubeRoot](../Proofs/CubeRoot.lean) proves the stronger statement
`Sides.cube_jet` that two congruent monomials have identical exponents.
It works for negative exponents too.

## Four directions give ten integer coordinates

[ThreeCover](../Proofs/ThreeCover.lean) uses representatives
\(a^i b^j\) for \(0\le i,j<3\). A positive step from \(p\) to \(p'\)
gives \(r_p x r_{p'}^{-1}\). Eight steps along the chosen tree give
the identity. The other ten generate \(K\), by telescoping the steps.

Use the two ordinary exponent sums and the two row weights for each
of these four substitutions.

| Image of \(a\) | Image of \(b\) | Exponent controlling the row shift, up to sign |
|---|---|---|
| \(a\) | \(b\) | \(y\) |
| \(b\) | \(a\) | \(x\) |
| \(b\) | \(ba\) | \(x+y\) |
| \(b\) | \(b^{-1}a\) | \(x-y\) |

All these row shifts vanish on \(K\), so the weights are additive there.
[Nielsen invariance](../Proofs/Nielsen.lean) gives zero weights for
every kernel word. [CubeTests](../Proofs/CubeTests.lean) proves the
ten integer vectors `columns` on the generators. `independence` in
[CubeKernel](../Proofs/CubeKernel.lean) takes explicit integral combinations
of the ten equations to recover nine times each unknown multiplicity.
Thus `coordinate_kernel` identifies the common kernel **inside \(K\)**
exactly with its commutator subgroup. This equality concerns the ten
coordinates. Only the forward implication is established for Burau.

## Why this adds information at arbitrary depth

[CubeDepth](../Proofs/CubeDepth.lean) proves an infinite family of
separations. Set \(w_0=a^2\), \(w_{n+1}=[w_n,b^2]\), using
\([x,y]=xyx^{-1}y^{-1}\). For the parity cover \(E\) the word
\(w_n\) lies in \(\gamma_{n+1}(E)\). In particular all \(n\ge1\)
pass the parity-cover commutator test and the family reaches arbitrarily
deep terms of the lower central series of \(F\).

The weight vector starts at \((-2,2,0)\). At each step the new
component at \(i\) is the old component at \(i\) minus the one at
\(i+1\) modulo three. If all three differences were equal, their
sum would force them to be zero, making the previous vector constant.
Thus the vectors stay nonconstant. The walk sends \(K\) into an abelian
subgroup, so `nested_detected` excludes \(w_n\) from \([K,K]\)
for every \(n\). `nested_ne_one` concludes that none has identity
Burau matrix.

## Focused checks

```sh
lake build Proofs.CubeFilter Proofs.CubeDepth
lake env lean --stdin <<'LEAN'
import Proofs.CubeFilter
import Proofs.CubeDepth
open Burau4.ThreeCover
#print axioms coordinate_kernel
#print axioms mem_commutator_of_rho_eq_one
#print axioms nested_depth
#print axioms nested_detected
#print axioms nested_ne_one
#print axioms kernel_braid
#print axioms faithful_iff_eligible
LEAN
lake env leanchecker -v Proofs.CubeWalk
lake env leanchecker -v Proofs.CubeKernel
```

The build and the two individual replays passed. The audit listed only
`propext`, `Classical.choice` and `Quot.sound`.
