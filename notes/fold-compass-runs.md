# Run lengths and the lowest coefficient

Use the [binary corner criterion](fold-compass.md). All named results
below are Lean proofs in `Burau4.Compass`. The tests constrain a zero
of \(f_w=(B_w)_{00}\). Passing all of them is only necessary.

## An infinite family with an exact answer

[`lowest_stretches`](../Proofs/CompassStretches.lean) gives, for
arbitrary \(m_i\ge2,\ n_i\ge0\),
\[
 w=P^{m_1}Q^{n_1}\cdots P^{m_r}Q^{n_r},\qquad
 f_w=X^k p,\qquad
 k=\#\{i:n_i\equiv2\pmod3\},\qquad p(0)^2=1.
\]
Thus \(f_w\ne0\) for the entire family, including the empty word.
[`flip_corner`](../Proofs/CompassFlip.lean) gives the same nonvanishing
with the roles of \(P,Q\) exchanged. For example, \(P^2 Q^2 P^5 Q^5
P^2 Q^5 P^5 Q^2 P^5 Q^8\) has lowest degree five by counting runs.

## The four states

Split a word starting with \(P\) into blocks \(D_n=P Q^n\).
The diagonal change of basis \(C=\operatorname{diag}(1,X,X)\)
gives \(B_{D_n} C=C R_n\) with [polynomial matrices](../Proofs/CompassBlocks.lean)
\(R_n\). After three more \(Q\)'s the change in \(R_n\) is
\((-X)^n\) times a fixed matrix. The [constant and linear terms](../Proofs/CompassJets.lean)
needed below depend only on the following type.

| Type | Run length \(n\) |
|---|---|
| 0 | zero |
| 1 | \(1\bmod 3\) |
| 2 | \(2\bmod 3\) |
| 3 | positive multiple of three |

Use either a single block or a pair \(D_n D_{3k+2}\) as a tile.
Each pair contributes one guaranteed factor \(X\) to \(R_n R_{3k+2}\).
After dividing it out, the constant matrix preserves the plane
\((a,-a,c)\). The same holds for a single with no division.
[`Realizes`](../Proofs/CompassTiles.lean) records this statement and
the induced two-by-two matrix in coordinates \((a,c)\).

Up to sign the following vectors are stable under every tile.

| State | \((a,c)\) |
|---|---|
| 0 | \((0,0)\) |
| 1 | \((1,0)\) |
| 2 | \((1,1)\) |
| 3 | \((0,1)\) |

Read from right to left. The four digits in each table entry are
the images of states \(0,1,2,3\) respectively. The type is always
that of the **first** block of the tile.

| Type | Single | Pair |
|---|---|---|
| 0 | 0220 | 0022 |
| 1 | 0110 | 0231 |
| 2 | 0330 | 0123 |
| 3 | 0220 | 0312 |

[`double_scan`](../Proofs/CompassStates.lean) checks whether the
square of a product on the plane vanishes by scanning twice from
states 1 and 3. Both must end at 0.

For the corner, set aside one terminal block \(D_n\) and tile the
prefix. Initialize from the terminal type by the list \(1,1,3,2\).
If the prefix has \(k\) pairs, every coefficient below \(k\)
vanishes. The coefficient at \(k\) is \(\pm1\) if the scan ends in
state 1 or 2, and zero otherwise. See
[`lower_zero`, `corner_coeff` and `detects_iff`](../Proofs/CompassCoefficient.lean).
A failed scan need not mean a vanishing corner. For \(P Q^2\) it gives
zero at degree zero, but \(f_{PQ^2}=-X(1+X)^2\).

For the infinite family above, group the last two \(P\)'s of
\(P^m Q^n\) into \(D_0D_n\). Use a pair if \(n\equiv2\pmod3\) and
two singles otherwise. Extra \(P\)'s are singles of type 0. Each
group preserves state 2. Crucially, even the rightmost group supplies
state 2 on the first column by
[`terminal_pair` and `terminal_single`](../Proofs/CompassTerminal.lean).
This last argument allows the final block to belong to a pair.

## Varying one run in an arbitrary context

Fix \(l,r\) and write \(g_n=f_{l Q^n r}\). Define
\[
 J=(-X,-1,1)^t(X,1,X), \qquad e=(B_l J B_r)_{00}.
\]
The two identities \(Q^3=I+(1+X)J\), \(JQ=-XJ\) give
\[
  g_{n+3}-g_n=(1+X)(-X)^n e
\]
by [`vary_succ`](../Proofs/CompassIncrement.lean).
At \(X=-1\) both steps are signed permutation matrices and all
entries of \(J\) are units. Thus \(\epsilon=e(-1)\in\{-1,1\}\).
Taking the derivative gives
\[
  g'_{i+3k}(-1)=g'_i(-1)+k\epsilon.
\]
For each residue \(i\) there is **at most one** possible quotient
\(k\) for a zero, namely \(-\epsilon g'_i(-1)\).
[`run_forced` and `slope_inj`](../Proofs/CompassSlope.lean) apply
with no assumptions on the context. Apply `flip_corner` to treat a
\(P\) run. These equations for different runs derive from the same
derivative condition. They should not be counted as independent tests.

## Tests on a closed root

For a nonempty closed \(w\), put \(a=2h(w)\). Write `Square w` for
the condition \(B_w^2=X^a I\) together with closure and nonemptiness.
It is stable under [rotation and retracing](../Proofs/CompassCycle.lean)
and [flipping and reversal](../Proofs/CompassFlip.lean).

* For any tiling of \(w\), the number of pairs is at most \(|w|/4\),
  strictly below \(h(w)\). The induced plane product must have square
  zero ([`tiles_zero`](../Proofs/CompassFilter.lean)). In particular,
  [`no_pairs`](../Proofs/CompassPatterns.lean) rules out any
  concatenation of \(D_n D_{3k+2}\) with \(n>0\). Those plane
  matrices all have determinant one.
* If \(w w=s r\) with \(r\) nonempty, and a tiling of \(s\) has
  \(k\) pairs with \(|r|+k+2\le a\), its plane product itself must
  vanish ([`Realizes.interval`](../Proofs/CompassIntervals.lean)).
  The key [identity](../Proofs/CompassSeam.lean) is
  \(B_r H B_{\operatorname{back}(r)}=X^{|r|}H\) for a fixed
  polynomial matrix \(H\) satisfying \(H^2=X^2 I\).
* [`Square.defect`](../Proofs/CompassDefect.lean) forces cyclically
  adjacent \(D_n,D_m\) with either \(n>0,\ m\equiv2\pmod3\), or
  \(n\equiv2,\ m\equiv1\pmod3\). Otherwise the
  [safe grouping](../Proofs/CompassSafe.lean) pairs every type 2
  with a preceding zero and propagates a nonzero coordinate.

[`faithful_iff_remaining`](../Proofs/CompassObstructions.lean)
combines the criteria. It suffices to check \(f_{s d s}\ne0\)
when the closed root \(s d\) passes the cyclic tests and \(s d s\)
passes the open tests in both directions. The implication from
nonfaithfulness to this restricted shape uses the last column of \(P\)
or the middle column of \(Q\) as explained in the
[corner reduction](fold-compass.md). The open tests include the
cyclic tests on the retraced path with a final triangle.

The [long-run estimates](fold-compass-gaps.md) also handle arbitrary
two-run pieces between long P runs. The [complementary-word
symmetry](fold-compass-symmetry.md) uses the seam identity to recover
a deleted run on a square root and bound the whole length.
