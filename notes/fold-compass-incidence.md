# A single Laurent equation for the four-strand kernel

**Lean-verified partial result.** Import
[`Proofs.CompassIncidenceReduction`](../Proofs/CompassIncidenceReduction.lean)
and open `Burau4.Compass.Signal.Band.Spectrum.Incidence`.
The main statements are `faithful_iff_cut`, `faithful_iff_remaining` and
`unfaithful_iff_remaining`. They leave an unbounded problem. Neither
alternative in `Challenge.lean` has been discharged.

The [two-specialization tests](fold-compass-pole.md) extend the pair
exclusion to unequal powers, constrain arbitrary intervening vertex
words and recover any missing outside letter of an accepted walk.

The [signed leading coefficients](fold-compass-crest.md) allow jumps
of size two and prove freeness for pairs of conjugate powers.
The [two-shear criterion](fold-compass-gate.md) turns orthogonality
outside two double cosets into an explicit kernel witness and gives
a sharp width bound at the opposite corner.

Use the [folding generators](fold-to-free-group.md) \(a,b\) and set
\[
  G_i(k)=b^{-i}a^k b^i,\qquad
  H=\langle G_0(1),G_1(1)\rangle,\qquad L=G_0(1)G_1(-1).
\]
Write \(X\) for the normalized matrix after substituting \(t=-z\).
Use zero-based indices, and write its first column as \((r,y,c)^t\).
Call \(x\) a hit when \(y+c=0\).

[`faithful_iff_cut`](../Proofs/CompassIncidenceCertificate.lean) proves
\[
   \rho\text{ is injective}
   \quad\Longleftrightarrow\quad
   \forall x\in F(a,b),\quad X(x)_{10}+X(x)_{20}=0\ \Longrightarrow\ x\in H .
\]
The following two exclusions hold even when arbitrary factors in \(H\)
are allowed at **both** ends.

* [`two_powers`](../Proofs/CompassIncidenceOpposite.lean) handles
  \(G_i(k)G_j(-k)\) for \(i\notin\{0,1\}\) and \(k\ne0\).
  A hit is possible exactly when \(j=i\).
* [`Separated.no_hit` and `Separated.distinct`](../Proofs/CompassIncidenceSeparated.lean)
  handle any nonempty product of \(G_{i_s}(k_s)\) with first and last
  levels outside \(\{0,1\}\), all \(|k_s|\ge3\), and every
  \(|i_s-i_{s+1}|\ge3\). There is no hit. Its Burau matrix, even with
  the two extra factors, differs from that of every word in \(H\).
  Interior levels may include 0 and 1. Signs and changes of direction
  are unrestricted.

## From a hit to an explicit kernel braid

Let \(\sigma\) fix \(a\) and send \(b\) to \(a^{-1}b\).
[`fixed_iff`](../Proofs/CompassIncidenceFixed.lean) computes its fixed
subgroup as \(H\). In reduced Schreier coordinates the shear translates
the labels by heights. Fixing them forces successive pairs of crossing
letters \(b^{-1},b\), with arbitrary intervening axis powers.

On matrices the shear conjugates by \(\operatorname{diag}(z,1,1)\).
When a word \(w\) preserves the first coordinate line, this conjugation
leaves the lower two rows unchanged. Hence \(X(\sigma(w)w^{-1})\)
has standard lower rows and determinant one. The trace-three rigidity
theorem then gives \(X(\sigma(w))=X(w)\)
([`fixed_matrix`](../Proofs/CompassIncidenceShear.lean)).

The loop \(L\) acts by \(z^{-2}\) on the **whole plane** \(y+c=0\).
Thus for a hit \(x\), \(w=x^{-1}Lx\) preserves the first coordinate line.
The certified braid is
\[
             \mathrm{foldFree}\big(\sigma(w)w^{-1}\big).
\]
If it were trivial, \(\sigma(x)x^{-1}\) would commute with \(L\), hence
equal \(L^q\) by [the free centralizer theorem](fold-compass-vertex.md).
At \(z=1\) every hit has \(X(x)=I\), by the bottom-row formula for
powers of \(X(b)\). In particular \(r\ne0\). The shear fixes \(r\) while
left multiplication by \(L^q\) scales it by \(z^{-2q}\), forcing \(q=0\).
This gives \(x\in H\). Conversely any kernel braid has a folding word,
and the restriction to \(H\) is injective. See
[`hit_transport`](../Proofs/CompassIncidencePlane.lean) and
[`certificate`](../Proofs/CompassIncidenceCertificate.lean).

## Eliminate the two end factors

The test `accepts` asks if some \(H\)-prefix can make the column a hit.
It is unchanged by either end factor. On \(p=(y,c)\) use the operations
\[
  D_i(y,c)=(z^i y,c),\qquad
  E=\begin{pmatrix}
    -P & -(z+z^{-1})(1+z^{-1})\\
    1+z & P
  \end{pmatrix},\qquad P=1+z+z^{-1}.
\]
[`reach_iff`](../Proofs/CompassIncidenceOrbit.lean) identifies acceptance
with the orbit of the line \(y+c=0\) under \(D_i,E\). The two generators
of \(H\) with the second inverted act by \(D_1,ED_1E\).
An unmatched reflection at the end can be handled because \(D_1E\)
preserves the line.

Write \(h(f)\) for the largest exponent, \(w(f)=h(f)+h(f(z^{-1}))\),
with \(h(0)=0\). Set \(d=h(y)-h(c)\).

1. If \(D_{-d}p\) lies on the line, accept.
2. Otherwise replace \(p\) by \(E D_{-d}p\). Reject if \(w(c)\) dropped
   by less than three. Repeat with the new pair.

The shift is forced. In the [orbit normal form](../Proofs/CompassIncidenceNormal.lean),
after removing an initial turn the two high exponents agree. The two
inverse highs agree on the line and differ by one after a genuine
reflection. The exceptions \(E^2=1\) and \(E D_{-1}\) on the line are
removed before using the strict degree inequalities. Each genuine
reflection increases the second width by at least three in the
construction direction. See [`built_ends`](../Proofs/CompassIncidenceWidth.lean)
and [`check_iff`](../Proofs/CompassIncidenceDescent.lean).

[`prefixFor`](../Proofs/CompassIncidenceSolver.lean) reconstructs a
correcting prefix with at most \(\lfloor w(c)/3\rfloor+2\) powers.
For the decision alone the sharper bound on reflections is
\[
       \left\lfloor \frac{\max(0,w(c)+1-w(r))}{3}\right\rfloor .
\]
Indeed \(1-y\bar y+(z+z^{-1})c\bar c=r\bar r\), with bar denoting
inversion of \(z\). The left side is invariant under both operations,
and its high exponent on a nonzero line pair is \(w(c)+1\). This proves
[`bounded_scan`](../Proofs/CompassIncidenceBudget.lean).
The Lean test is a bounded recursive proposition. The reconstruction
uses classical decisions, with no executable search required by the proof.

## Five integers before the Laurent calculation

Let \(\mu_j\) be the \(j\)-th logarithmic derivative at \(z=1\).
For a product of the \(G_i(k)\), put \(q=\mu_2(y+c)\).
The following recurrence computes \((a,t,p,b,q)\) using integers only.
Here \(a,b\) denote counters. For one power put \(u=i(i-1)\) and
\(v=(2i-1)u\), then take
\[
  (k,(1-2i)k,ku,kv,k^2v+2kv+3ku).
\]
In concatenating two records add the first four entries and take
\[
 q_{\rm new}=q+q'+2(3pt'-2ab'-6tp').
\]
[`correct_gen` and `correct_word`](../Proofs/CompassIncidenceRecurrence.lean)
prove the formulas using the [second derivative of a conjugate](../Proofs/CompassIncidenceGenerator.lean)
and the [product rule](../Proofs/CompassIncidenceStats.lean).
In particular \(\mu_1(y)=-2b-6p,\ \mu_1(c)=2b+3p\).

Every accepted word satisfies
\[
                   p=0,\qquad 4b\mid q.
\]
This includes \(q=0\) when \(b=0\). The reason is that
\(\mu_1(y+c)=0,\ \mu_2(y+c)=2s\mu_1(y)\) for some integer \(s\)
on the orbit when \(y(1)=c(1)=0\). A turn adds its exponent to \(s\),
and reflection sends \(s\) to \(-s-1\).
Thus \(q=-4sb\). [`slope_test`](../Proofs/CompassIncidenceBias.lean)
also bounds \(|s-d|\) by \(w(c)-w(r)\) unless alignment already succeeds.

For \(G_i(k)uG_j(-k)\) with \(u\in H\), \(i\notin\{0,1\}\) and
\(k\ne0\), write \(m,n\) for the exponents of \(G_0(1),G_1(1)\)
in the abelianization of \(u\). Its record is \((m+n,m-n,0,0,0)\).
Set \(F(i)=9(m-n)+2(2i-1)(m+n)\).
[`pairing`](../Proofs/CompassIncidenceBridge.lean) and
[`matched_test` and `reflected_test`](../Proofs/CompassIncidenceExclusion.lean)
give just two possibilities for acceptance.

* \(j=i\) and \(F(i)=0\).
* \(j=1-i\) and \(4(2i-1)\mid F(1-i)+(2-11k)(2i-1)\).

In particular \(2i-1\mid 9(m-n)\) in both cases. If \(X(u)_{00}=z^{-r}\)
with \(r=m-n\ne0\), this leaves only finitely many levels for that
fixed middle word, independently of \(k\).

## The degree argument for the two exclusions

On a column \((r,y,c)\) a forward crossing sends it to
\(((E p)_1,r,(E p)_2)\), with \(p=(y,c)\) and the two components of
\(Ep\) numbered one and two. A backward crossing is the same operation
conjugated by swapping \(r,y\). Track a column and its dual
\((\bar r,\bar y,z\bar c)\). Duality commutes with the forward crossing
and negates the axis exponents.

For a nonzero reachable pair both coordinates are nonzero and
\(w(y)-w(c)\) is either one or zero. In the zero case alignment must
already succeed. The width difference is the sum of the two offsets
of the column and its dual, plus one
([`Gap.test`](../Proofs/CompassIncidenceCompare.lean)).
This turns two one-sided upper bounds into an obstruction.

* For [separated products](../Proofs/CompassIncidenceSeparated.lean),
  at the end of each interior crossing run the column in the current
  orientation has \(h(r)=h(c)=h,\ h(y)=h-1\), and the dual has the
  same property with its own height. Initially \(y=0\) is allowed.
  After an axis power of magnitude at least three, two crossings
  suffice to get \(h(y)\le h-1\) and the third restores equality.
  [`Both.block`](../Proofs/CompassIncidenceBlock.lean) proves this in
  either orientation. [`Both.reject`](../Proofs/CompassIncidenceLast.lean)
  also covers a final run of just one usable crossing by bounding
  the two offsets together.
* For **opposite exponents with no middle word**, it suffices to
  exclude \(j=1-i\). The integer test forces \(k\equiv2\bmod4\)
  and \(4s=11k-2\). The separated case deals with \(|k|\ge3\).
  The remaining tie at magnitude two needs extra information.
  If \(B\) denotes the forward crossing, the three linear forms
  \[
    U=r+zy+(z+z^{-1})c,\quad W=r+y+(1+z^{-1})c,\quad
    V=r+z^{-1}y+z^{-1}(z+z^{-1})c
  \]
  scale under \(B\) by \(z,1,z^{-1}\), respectively.
  The switch \(J_k(r,y,c)=(z^{-k}y,z^kr,c)\) satisfies
  \[
       U J_{-2}=(1+z)(z+z^{-1})W-zP V .
  \]
  See [`plus_change`](../Proofs/CompassIncidenceForms.lean).
  For \(i=-n\) the column is \(B^n J_k B^{2n+1}J_k B^n(0,1,0)^t\).
  For \(i=n+1\) negate \(k\) and reflect its lower pair, with \(n\ge1\)
  in both cases. [`tie`](../Proofs/CompassIncidenceTie.lean) proves
  that the expression with \(J_{-2}\) has \(h(y)=h(c)=2n+3\).
  Its dual has offset at most \(-1\) if reachable.
  Hence alignment is forced, but the offset cannot be the required
  slope. [`incompatible`](../Proofs/CompassIncidenceForce.lean) and
  [`no_reflection`](../Proofs/CompassIncidenceOpposite.lean) finish
  both signs and orders.

## What remains

Every hit is a product \(Y(w)\) of unit powers of the \(G_i\).
A freely reduced such word belongs to \(H\) exactly when all its levels
are 0 or 1. Strip those levels from the two ends of any candidate.
[`faithful_iff_remaining`](../Proofs/CompassIncidenceReduction.lean)
says that it suffices and is necessary to reject all remaining outer
words which pass the integer test and avoid the two excluded families.
For any acceptance, `counterexample` returns the two required properties
of `testBraid (Y w)`. The number of words is still unbounded. In
particular, the two-power argument does not handle an arbitrary middle
word when its divisibility constraints vanish.

All 41 modules from `CompassIncidenceFixed` through
`CompassIncidenceReduction` passed individual Lean checks and individual
`leanchecker` replays. The axiom audits of the reductions, witness,
arithmetic test and exclusion theorems report only `propext`,
`Classical.choice` and `Quot.sound`. No Comparator verdict is claimed.
