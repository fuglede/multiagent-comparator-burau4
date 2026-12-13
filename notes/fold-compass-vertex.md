# Vertex intersections and a family detected at unbounded order

**Lean-verified partial results.** Import `Proofs.CompassVertexDecode`
and open `Burau4.Compass.Signal.Band.Spectrum`. The proofs use the
[folding reduction](fold-to-free-group.md) and the
[two-level vertex subgroup](fold-compass-band.md).
There is no bound on word length, nesting depth or exponent size.

The [single-equation reduction](fold-compass-incidence.md) uses the
fixed plane of the loop up to scalar to turn a single vanishing sum of
entries into a kernel witness. It also eliminates the two outer vertex
factors by a bounded degree descent.

## A family on which the matrix determines the word

Write \(a,b\) for the folding generators, \(c=b^{-1}ab\),
\(d=c^{-1}\), \(H=\langle a,d\rangle\) and \(L=ad\). Write
\(W=\rho\circ\mathrm{foldFree}\). Choose integers \(j\notin\{0,1\}\)
and \(k\ne0\). Start with \(x=b^{-j}a^k b^j\). Given a list on
\(\{a,d\}\), read it **from right to left**, replacing \(x\) by
\([u,x]=uxu^{-1}x^{-1}\) for each letter \(u\). Finally choose
\(f,g\in H\) independently.

[`recover`](../Proofs/CompassVertexDecode.lean) proves that
\(W(fxg)\) determines **all five inputs** \(f,g,\text{list},j,k\).
The factors \(f,g\) are elements of the free group. Their spellings
may of course admit free reductions. For example, the theorem
distinguishes all \(2^n\) lists at depth \(n\), even if the two outer
factors and the seed are allowed to change in the comparison.

There are two more conclusions for a larger class of lists. At each
step one can use **any** \(u\in H\) whose line exponent is odd.
For a fixed list and seed, [`nest_unique`](../Proofs/CompassVertexNest.lean)
still determines both outer factors. [`excludes`](../Proofs/CompassVertexDecode.lean)
shows \(W(fxg)\notin W(H)\), so in particular this word cannot lie in
the Burau kernel. The list may be empty in all three theorems.

## Exact intersection theorem

Use the normalized reflection frame with \(t=-z\). Write \(X(x)\)
for its Laurent matrix, \(V(x)=X(x)|_{z=1}\) and \(D(x)\) for its
derivative there. Matrix equality in this frame is equivalent to
equality under \(W\) by [`rho_eq`](../Proofs/CompassVertexTransport.lean).
The group \(H\) acts by block matrices on the first coordinate and
the complementary plane, with \(V(h)=I\) for \(h\in H\).
The multiplier on the first coordinate is \(z^{-K(h)}\).
This defines the line exponent, with \(K(a)=K(d)=1\).

Suppose that \(X(x)\) moves the first line, i.e. at least one of
\(X(x)_{10},X(x)_{20}\) is nonzero. Consider all pairs
\[
  f,g\in H,\qquad W(f)W(x)=W(x)W(g).
\]
Since \(W\) is injective on \(H\), the pairs describe
\(W(H)\cap W(x)W(H)W(x)^{-1}\) without multiplicity.
[`intersection` and `cyclic`](../Proofs/CompassVertexCriterion.lean)
show that the intersection is trivial except in the following two
mutually exclusive cases. In each case all pairs are the simultaneous
integer powers of one indicated pair.

* **Edge.** \(W(x)\in W(H)W(b)^{\pm1}W(H)\).
  The generating pair is conjugate separately inside \(H\) to
  \((a,d^{-1})\) or \((d,a^{-1})\). Here \(X(x)_{00}=0\).
* **Peripheral.** There are \(u,v\in H\) such that
  \(W(u^{-1}xv)\) commutes with \(W(L)\). The generating pair is
  \((uLu^{-1},vLv^{-1})\). Here \(V(x)=I\), hence \(X(x)_{00}\ne0\).

See [`Edge.generates` and `Rim.generates`](../Proofs/CompassVertexCyclic.lean).
The peripheral condition is called `Rim` in Lean. No example outside
\(H\) is claimed. In fact, for \(x\notin H\) such a pair \(u,v\)
would give a nonidentity kernel braid
\[
           \mathrm{foldFree}\big([L,u^{-1}xv]\big).
\]
The free centralizer of \(L\) is cyclic because the loop has signed
area \(-1\) in the Heisenberg quotient and cannot be a proper power.
See [`free_centralizer`](../Proofs/CompassVertexPrimitive.lean) and
[`certify` and `moved_witness`](../Proofs/CompassVertexWitness.lean).
Consequently **any** nontrivial intersection with a moved line and
\(X(x)_{00}\ne0\) suffices for unfaithfulness.

[`faithful_iff_rim`](../Proofs/CompassVertexWitness.lean) proves
that faithfulness is equivalent to every `Rim` word belonging to \(H\).
This last equivalence quantifies over **all** \(x\), including those
that fix the line. A nonidentity kernel word would itself fix the line,
satisfy `Rim` and lie outside \(H\). The moved-line theorem alone
does not exclude such words.

## Why a monomial eigenvalue is restrictive

[`classify`](../Proofs/CompassVertexClassify.lean) is the key step.
Let \(h\ne1\) lie in \(H\), let \(K=K(h)\), and let \(F\) be its
plane block. A plane eigenvalue \(z^p\) implies
\[
       \det F=z^K,\qquad \operatorname{tr} F=z^p+z^{K-p}.
\]
[`of_eigen`](../Proofs/CompassVertexSplit.lean) derives this directly
from the two coordinates of a nonzero eigenvector over the Laurent
domain. Only the displayed trace and line exponent are needed from
here on.

1. **At one.** The vertex formula gives \(K=m-n\) and
   \(F'(1)=\left(\begin{smallmatrix}m-9n&-12n\\6n&8n\end{smallmatrix}\right)\).
   Apply the second logarithmic derivative to the determinant and
   trace at one. Since \(F(1)=I\), one obtains
   \[
        (2p-K)^2=9K^2-8(m+n)^2\le9K^2 .
   \]
   This is [`Split.gap`](../Proofs/CompassVertexGap.lean).

2. **At infinity.** Take a shortest spelling up to \(H\)-conjugacy
   in nonzero powers of \(a,d\).
   [`normal`](../Proofs/CompassVertexPaired.lean) leaves a single
   power or an alternating list with complete pairs. In the mixed
   case write \(i_1,\ldots,i_s\) for the exponents, so \(K=\sum i_j\).
   The plane trace has highest exponent and relative next coefficient
   \[
     h_\infty=\sum_j (1+\max(i_j,0)),\qquad
     \frac{[z^{h_\infty-1}]\operatorname{tr} F}
          {[z^{h_\infty}]\operatorname{tr} F}
          =\#\{j:|i_j|\ne1\}.
   \]
   Indeed a pair contributes two diagonal steps alternating with
   a fixed reflection. The leading signs of its two plane rows
   are opposite. At a nonzero step the two candidate degrees differ
   by \(|i_j|\), so a unit step cancels exactly one contribution to
   the relative next coefficient. The last join takes the trace.
   See [`trace_top`](../Proofs/CompassVertexHead.lean).

3. **Equality cases.** The inequalities \(h_\infty>0\) and
   \(h_\infty>K\) force the two monomials in the trace to have
   a gap of at least two. The next coefficient vanishes, so all
   runs have magnitude one. If there are \(s\) runs, then
   \(2h_\infty-K=3s\). The bound at one forces \(s\le|K|\),
   so all signs agree. [`flat`](../Proofs/CompassVertexExtremal.lean)
   and [`powers`](../Proofs/CompassVertexPower.lean) conclude that
   \(h\) is conjugate within \(H\) to \(L^{K/2}\), with
   \(p\in\{-K,2K\}\). A single power instead has \(p\in\{0,K\}\).
   In both cases \(K\ne0\).

For an intertwining pair the lower part of the moved first column
is a plane eigenvector with exponent \(-K(g)\). Equality of the
full traces gives the reversed split for \(g\), even when
\(X(x)_{00}=0\). Comparing the possibilities gives opposite indices
for single powers and equal indices for loop powers. In particular
the line exponent has trivial kernel on the intersection. Applying
this to the quotient of two pairs proves uniqueness at each index.
The [root theorem](fold-rigidity.md) removes powers. In the single
power case, [`centralizer` and `no_reverse`](../Proofs/CompassVertexAxis.lean)
show that the centralizer of \(W(a)\) inside the folding image is
exactly its powers and no element conjugates it to its inverse.
This yields the two orientations of the edge case.

## Decoding at arbitrary depth

Put \(\delta=z-1\). If \(V(x)=I\) and a nontrivial pair exists,
[`direction`](../Proofs/CompassVertexDirection.lean) gives
\[
   (X(x)_{10},X(x)_{20})=r(y,z'),\quad r\ne0
   \quad\Longrightarrow\quad y(1)+z'(1)=0 .
\]
When the line moves, take the peripheral generating pair and cancel
the common Laurent factor \(r\) in its plane eigenvector equation.
The first derivative of the left member is unchanged by vertex
conjugation. Its bottom row on the plane is \((-6,-8)\) and its line
derivative is \(-2\), giving the asserted direction.

If \(X(x)-I=\delta^n U\), then the corresponding quotient for
\([u,x]\) at order \(n+1\) has value \([D(u),U(1)]\), the matrix
commutator. This is [`Layer.step`](../Proofs/CompassVertexLayer.lean).
For the seed the lower first-column pair at order one is
\[
     s\,(-4(j+1),4j+1),\qquad s=kj(j-1)\ne0.
\]
After removing the common factor \(s\), an even first coordinate
and odd second coordinate persist under every odd-index vertex
step by [`OddIndex.next`](../Proofs/CompassVertexParity.lean).
This precludes the direction above, proving trivial intersection
and uniqueness of the two outer factors.

For \(a,d\) the two rules on the unscaled pair are
\[
    (P,Q)\mapsto(2P,Q),\qquad
    (P,Q)\mapsto(10P+12Q,-6P-7Q).
\]
Now \(4\mid P\) and \(Q\) is odd throughout. The first coordinate
after a step is congruent to \(0\) or \(4\) modulo eight according to
the rule. [`decode`](../Proofs/CompassVertexDigits.lean) uses cross
multiplication to distinguish the two even with unknown nonzero
scales. Each rule is injective over the integers. The first nonzero
transverse order gives the list length plus one and its leading
pair is unchanged by either outer factor
([`Read.unique`](../Proofs/CompassVertexReading.lean)).
Peeling the list recovers the scaled seed. The seed coordinates
sum to \(-3s\), which recovers \(s\), then \(j\) and finally \(k\).

## Checks

All 31 `CompassVertex…` modules passed individual Lean checks and
individual `leanchecker` replays. The axiom audits for the classification,
intersection, witness, higher-order test, recovery and exclusion
theorems reported only `propext`, `Classical.choice` and `Quot.sound`.
This work uses no enumeration of braid words and leaves both challenge
declarations unchanged.
