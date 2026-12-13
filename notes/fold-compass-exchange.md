# Two lines and a cyclic trace test

**Lean-verified reduction.** Import `Proofs.CompassPivotCertificate` and
open `Burau4.Compass.Pivot`. For the [binary matrices](fold-compass.md),
faithfulness is equivalent to the following assertion.

> For every \(n\ge21\), no word \(w\) with exactly \(n\) copies of
> each of \(P,Q\) satisfies \(\operatorname{tr} B_w=3X^n\).

[`faithful_iff_equal`](../Proofs/CompassPivotCertificate.lean)
states this directly for `Function.Injective rho`.
Given any positive equal count and the trace equality, `equal_decode`
proves that the explicit braid `decode w` is nonidentity and has
identity Burau matrix. It takes the free group component of the
reflection spelling of the path starting at S and applies `foldFree`.
The path only needs to be read once.

[`faithful_iff_cyclic_trace`](../Proofs/CompassPivotTrace.lean) only
needs words \(w=sQ\) with \(s\) in the smaller set `family n`.
[`family_finite`](../Proofs/CompassPivotBalanced.lean) bounds the
length of \(s\) by \(2n-1\), in fact its counts are \(n,n-1\).
The index \(n\) remains unbounded.

Three equivalent targets on this same family are available. Each row
is a separate universal nonvanishing problem. The zero sets need not
coincide word by word.

| Polynomial to keep nonzero | Lean theorem |
|---|---|
| \(\operatorname{tr}(B_{sQ})-3X^n\) | `faithful_iff_cyclic_trace` |
| \((B_s)_{00}\) | `faithful_iff_balanced` |
| \(\operatorname{tr}(B_{PsP})-X^{n+1}\) | `faithful_iff_pivots` with `inspect := fun _ => ∅` |

The hypotheses on `family n` apply to every cyclic cut and to the
cycle obtained by exchanging P and Q. In particular every cut must
resist both [pivot moves](fold-compass-pivot.md). At each cut ending
in Q, its deletion has to pass the older corner tests, and replacing
it by a P on each side gives an odd square candidate. The original
cycle must also pass the [nine-state test](fold-compass-nine.md).
`faithful_iff_pivots` permits additional tests after any chosen
sequences of moves, even when intermediate words are longer.

## What two lines determine

Use the seed columns \(v_P=(1,-X,X)^t,\ v_Q=(X,1,-1)^t\) and rows
\(r_P=(1,1,X),\ r_Q=(X,1,X)\). Write \(L_d=v_d r_d\),
\(\delta=1-X+X^2\) and \(h(w)=\lfloor(2p+q)/3\rfloor\) for counts
\(p=\#P,\ q=\#Q\). Equality of projective images means proportionality
over the fraction field, expressed in Lean by clearing two nonzero
polynomial factors.

[`pair_iff`](../Proofs/CompassPivotPair.lean) proves the unconditional
matrix equivalence
\[
  \bigl[B_l v_d\bigr]=\bigl[B_r v_d\bigr]\quad(d=P,Q)
  \quad\Longleftrightarrow\quad
  X^{h(r)} B_l=X^{h(l)} B_r .
\]
For the proof put \(A=X^{|r|+1}B_r^{-1} B_l\), a polynomial matrix
by the [cleared inverse formula](../Proofs/CompassMatchInverse.lean).
The [energy identity](../Proofs/CompassPivotEnergy.lean) extends to
\(A\). If it preserves a seed line then [`read_relative`](../Proofs/CompassPivotImages.lean)
shows that the corresponding row has exactly the same eigenvalue.
Thus \(A\) commutes with \(L_d\).

The simultaneous [centralizer](../Proofs/CompassPivotCentral.lean)
consists of matrices of the form
\[
 A=\begin{pmatrix}x&0&0\\0&x-Xy&-Xy\\0&y&x+y\end{pmatrix}.
\]
To get the first row and column, put \(D=L_P-L_PL_Q\).
Then \(XD+L_QD=(X+X^3)(1-X)E_{00}\). The remaining entries follow
from commutation with \(L_P\).

At \(X=1\) every step acts by a cyclic permutation on the plane of
coordinate sum zero. So does every cleared inverse. Testing the
differences of consecutive basis vectors forces
[\(x(1)=1,\ y(1)=0\)](../Proofs/CompassPivotSpecial.lean).
The determinant \(x^2(x+(1-X)y)\) divides a power of \(X\).
Both factors \(x,\ x+(1-X)y\) are therefore powers of \(X\) with
coefficient one. Their derivatives at one agree, so the powers agree
and \(y=0\). [`rigidity`](../Proofs/CompassPivotRigidity.lean) makes
\(A\) scalar. The determinant fixes the difference of the exponents
in `pair_iff`.

## One line and the two branches

[`faithful_iff_core`](../Proofs/CompassPivotRecovery.lean) proves that
faithfulness is equivalent to recovering the word from \([B_w v_P]\)
up to deletion of trailing P's. Here the exact polynomial comparison
`agrees` uses the [scanned moment](../Proofs/CompassPivotSignature.lean)
to predict the relative shift. There is also a single Laurent
[overlap test](../Proofs/CompassPivotRelative.lean) for either line.

Indeed a common P-line image makes \(A\) commute with \(P^3\).
In the reflection model this identifies the two conjugates of the
positive triangle by the two paths. For an empty word or a word
ending in Q, the route followed by the triangle and the reversed
route is [reduced](../Proofs/CompassPivotRooted.lean). Faithfulness
then gives equality of the spellings, from which the word is read off.
Independently of faithfulness, if two distinct nonempty words ending
in Q collide, [`sameLine.colors`](../Proofs/CompassPivotCollision.lean)
forces six occurrences of every color across the two routes after
omitting the initial color from each. Their lengths sum to at least 20.

Let \(\bar r\) mean reversal with P and Q exchanged. A disagreement at
the first letter can be folded into just one path. For either letter
\(a\), write \(a'\) for the other letter. [`join_iff`](../Proofs/CompassPivotCross.lean)
proves
\[
 [B_{a'l}v_d]=[B_{ar}v_d]
 \quad\Longleftrightarrow\quad
 B_{\bar r a l}\text{ sends }[v_d]\text{ to }[v_{d'}].
\]
The identity uses the [seam](../Proofs/CompassPivotJoin.lean)
\[
 S=\begin{pmatrix}-X&-X-1&-X-X^2\\0&X&0\\0&0&X\end{pmatrix},
 \qquad S^2=X^2 I,\qquad L_{d'}S=SL_d.
\]
For either fixed \(d\), the nonexistence of such a transport is
itself equivalent to faithfulness (`faithful_iff_cross`). A transport
would give a projective collision by inserting three copies of
\(d'\) before the path and three of \(d\) after it.

## Fixing the letter counts

A word exchanging **both** lines satisfies
\(B_w=X^k S\) for some \(k\ge0\), by [applying rigidity to
\(S B_w\)](../Proofs/CompassPivotExchange.lean). If faithfulness
fails, [positive monoid disjointness](../Proofs/CompassFree.lean)
gives equal matrices on words beginning with Q and P. Concatenating
these two words in both orders gives \(Ql,Pr\) with equal matrices
and equal letter counts. Now `join_iff` gives an exchange
\(w=\bar r P l\) with \(p=q+3\). For any such exchange
[`near.seam_of_exchange`](../Proofs/CompassPivotImbalance.lean) gives
\[
       B_w=X^{q+1}S,\qquad B_w^2=X^{2(q+2)} I .
\]
In the reflection frame this word represents its initial reflection.
Deleting that reflection leaves a nonempty reduced kernel spelling,
so each color occurs at least fourteen times in the remaining
\(2q+2\) positions. Thus [\(q\ge20\)](../Proofs/CompassPivotTail.lean).

A shortest such exchange has matching end letters. Opposite end
letters could be [cancelled](../Proofs/CompassPivotShort.lean).
For matching ones the [merging formula](../Proofs/CompassPivotRecut.lean) gives
\[
 B_{asa}=X^k S\quad\Longleftrightarrow\quad
 B_{sa'}=X^{k+[a=Q]}I .
\]
The scalar equation permits another cut at any occurrence of \(a'\).
[`faithful_iff_trace` and `faithful_iff_cuts`](../Proofs/CompassPivotCuts.lean)
implement these restrictions directly at imbalance three.

For equal counts, concatenate \(ww\) with its letter exchange.
The [flip formula](../Proofs/CompassFlip.lean) makes the product
\(X^n I\) for \(n\) occurrences of each letter. Choose a shortest
nonempty equal-count scalar cycle. Rotate to \(sQ\). The merging
formula applied backwards gives \(B_{PsP}=X^n S\) and hence \(n\ge21\).
[`IdentityCycle.along`](../Proofs/CompassPivotIdentity.lean) carries
the scalar equation through arbitrary pivot paths, flips and rotations.
This proves the restrictions on `family n`.

## Why the trace suffices

For any closed even word, [`trace_even_iff`](../Proofs/CompassPivotTrace.lean)
identifies \(\operatorname{tr}B_w=3X^{h(w)}\) with the full scalar
equation \(B_w=X^{h(w)}I\). In the reflection frame we have a
determinant-one isometry \(G\). If its trace is three then so is its
inverse trace. Cayley–Hamilton applied to \(-G\) gives
[\((G-I)^3=0\)](../Proofs/CompassPivotThree.lean). The image of
\(G-I\) is orthogonal to the fixed space, and the Laurent form is
anisotropic. Thus a power of \(G-I\) vanishing forces each preceding
positive power to vanish, down to \(G-I\) itself.
See [`fixed_orthogonal`](../Proofs/CompassPivotUnipotent.lean)
and [`unipotent`](../Proofs/CompassPivotNil.lean).

## Verification and remaining question

The `CompassPivot` modules passed individual Lean 4.36.0 checks and
focused `leanchecker -v` replays. Axiom audits of `pair_iff`,
`faithful_iff_core`, `faithful_iff_cross`, `faithful_iff_lines`,
`faithful_iff_trace`, `faithful_iff_balanced`, `faithful_iff_pivots`,
`trace_even_iff`, `faithful_iff_cyclic_trace`, `decode_spec`,
`faithful_iff_equal` and `unfaithful_iff_certificate` reported only
`propext`, `Classical.choice` and `Quot.sound`.

The main statements and dependencies can be inspected with a short
check once the modules are built.

```lean
import Proofs.CompassPivotCertificate
open Burau4.Compass.Pivot
#check faithful_iff_equal
#check unfaithful_iff_certificate
#print axioms equal_decode
#print axioms faithful_iff_cyclic_trace
```

It remains to exclude the trace equality for all \(n\ge21\), or
to exhibit a word satisfying it. These reductions do not establish
either target in `Challenge.lean`.
