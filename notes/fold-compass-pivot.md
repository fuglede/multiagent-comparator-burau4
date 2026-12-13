# Changing the pivot of a reflection path

**Lean-verified reduction.** Import `Proofs.CompassPivotCertificate` and open
`Burau4.Compass.Pivot`. The [binary model](fold-compass.md) writes \(B_w\)
for the product of the two polynomial matrices \(P,Q\) in the order
specified by \(w\). Write \(p=\#P,\ q=\#Q,\ N=p+q\) and
\[
  h(w)=\left\lfloor(2p+q)/3\right\rfloor,\qquad
  U(w)=(-1)^N X^q .
\]

The [equal-count reduction](fold-compass-exchange.md) shows that a
failure of faithfulness would give a shortest nonempty word with
\(p=q=n\) and \(B_w=X^n I\). The moves below preserve this class.
Consequently any sequence of moves that shortens a proposed shortest
word excludes it. The moves also give tests for the three earlier
criteria, namely a corner zero, an odd square, or a return to the P line.

## The local rule

Choose one of the three colors as the pivot \(S\). Call the others
\(A,B\), in the order \(S\to A\to B\to S\) for P. A Q step goes
the other way. Split the path at every visit to a nonpivot color.
Between two visits there is either one step or a pair through \(S\).
Replace each piece according to the table and exchange \(A,B\) at
its two endpoints.

| Original start | Original piece | New start | New piece |
|---|---|---|---|
| A | P | B | PP |
| A | QQ | B | Q |
| A | QP | B | PQ |
| B | Q | A | QQ |
| B | PP | A | P |
| B | PQ | A | QP |

[`Leg`](../Proofs/CompassPivotTiles.lean) calls the single step short,
the two steps in the same direction long, and a reversal back.
The new path exchanges short and long. Applying the table again with
the new starting color recovers the original path. For example, from
A the path `P PP QQ` becomes `PP P Q`. It has lost one letter. A test
involving the whole path can use this saving even though the first
local move increased the length.

The [parser](../Proofs/CompassPivotParse.lean) starts at `some true`
for A or `some false` for B. It appends a final P if the original
path ends on S. This never happens on a closed path. For an open
corner test we require no padding. For the P-line test a terminal P
is harmless. The third choice of pivot, where the path starts at S,
is handled for the line test by prepending a P from B.

## Why the rule works

Let
\[
 T=\begin{pmatrix}1&0&0\\0&1+X&X\\0&-1&0\end{pmatrix},
 \qquad G_A=T^{-1},\quad G_B=T .
\]
For a replacement \(u\to v\) from \(a\) to \(b\),
[`changed`](../Proofs/CompassPivotTiles.lean) proves
\[
           \frac{B_u}{U(u)}G_b=G_a\frac{B_v}{U(v)}.
\]
Lean clears the denominators using `gauge true` \(=XT^{-1}\) and
`gauge false` \(=T\). The [six local identities](../Proofs/CompassPivotLocal.lean)
compose because the two intermediate gauges agree. Both gauges fix the
first coordinate vector and covector, the two
[seed vectors](fold-compass-line.md) \(v_P,v_Q\), and their associated
rows \(r_P,r_Q\). Thus the corner and each of the four overlaps
\(r_e B_u v_d\), divided by \(U(u)\), are
[unchanged](../Proofs/CompassPivotInvariants.lean). The four possible
line transports are [preserved](../Proofs/CompassPivotTransport.lean).

A closed path also preserves normalized trace. Each letter count
changes by the same amount, and \(h\) changes by that amount too.
The [closed calculation](../Proofs/CompassPivotCycle.lean) therefore
preserves the odd-square equation \(B_w^2=X^{2h(w)}I\). It preserves
the equal-count scalar equation by
[`IdentityCycle.pivot`](../Proofs/CompassPivotIdentity.lean).
A shortest witness can have at most as many long pieces as short ones.
This applies at **every cyclic cut** of a shortest closed witness.
[`Route`](../Proofs/CompassPivotRoutes.lean) allows arbitrarily many
changes, flips and, for closed paths, rotations. The old
[periodic](fold-compass-rays.md) and [sixth-root](fold-compass-cusp.md)
tests apply again at every tie in length.

## Returns to the P line

For the link \(L(w)=r_P B_w v_P\), reversal and trimming initial or
terminal P's also preserve \(L(w)/U(w)\).
[`play_share`](../Proofs/CompassPivotProgram.lean) composes all these
operations. Q occurrence and the property of returning to the P line
are preserved in both directions. If \(v\) is obtained from \(w\),
the difference of the [scanned moments](fold-compass-returns.md)
is exactly \(q(v)-q(w)\). The same holds for the orders and degrees
of the links. In particular for two independently obtained words
\(v,t\), [`degree_limits`](../Proofs/CompassPivotBounds.lean) gives
\[
  \deg L(w)-\operatorname{ord}_X L(w)\le p(v)+q(t)+2 .
\]

Choose a return containing Q by minimizing Q count first, then length.
For each of the three pivots the number of long QQ pieces is at most
the number of short Q pieces. The difference is exactly the change
in Q count. No sequence of moves lowers that count. At a tie it cannot
lower length either, and a tie in both inherits the previous
[three-block tests](fold-compass-matching.md).
[`faithful_iff_lines`](../Proofs/CompassPivotCriteria.lean) lets the
set of move sequences be chosen separately for each proposed word.
Even a sequence that first increases both counts can exclude a word
if a later step goes below the original minimum.

See [the exchange and trace argument](fold-compass-exchange.md) for
the resulting fixed-count criteria and the scope of the Lean checks.
