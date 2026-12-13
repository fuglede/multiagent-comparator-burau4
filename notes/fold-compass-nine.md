# Nine states at a cube root

Import [`Proofs.CompassNineCriteria`](../Proofs/CompassNineCriteria.lean)
and open `Burau4.Compass.Nine`. Use the [binary matrices](fold-compass.md)
\(P,Q\). Write \(p,q,N\) for the counts of P, Q and all letters,
\(B_w\) for the product and \(h=(2p+q)/3\) for a closed word.
The first jet at a point means the value and first derivative there.

* A [P-line return](fold-compass-returns.md) containing Q requires
  **at least eight Q's**. This eliminates the previous equality case at seven.
* The first jet of \(B_w^2=X^{2h}I\) at a primitive cube root,
  together with closure and the [moment equation](fold-compass-symmetry.md)
  \(M(w)=h+1\), is equivalent to a finite test on the run residues
  and nine integer linear equations. Call these three conditions `joint`.
* In any list of runs with specified directions and initial lengths,
  increase the lengths independently by multiples of six. The **positive**
  lengths that pass `joint` are either absent or all positive members of
  \(N_{\min}+12\mathbb N\). Both feasibility and \(N_{\min}\) have
  explicit formulas.
* Even adding the full first jet at \(-1\) leaves infinitely many false
  positives. In one twelve-run pattern the two tests together admit
  every length \(39+12k\), yet a leading coefficient argument excludes
  the entire pattern.

## The nine lines

Work in \(K=\mathbb Z[z]/(z^2+z+1)\), with
\(\operatorname{Tr}(a+bz)=2a-b\) and \(J(f)=z f'(z)\).
[The table](../Proofs/CompassNineData.lean) gives columns \(v_i\),
rows \(u_i\), and units \(\mu_{di}\) for \(0\le i<9\).
Here \(v_0=(1,-z,z)^t\). If the letter \(d\) takes \(i\) to \(j\), then
\[
  B_d(z)v_i=\mu_{di}v_j,\qquad
  u_j B_d(z)=\mu_{di}u_i,\qquad u_i v_i=2 .
\]
Read from **right to left**. Multiply the units and add costs
\(\operatorname{Tr}(\mu_{di}^{-1}u_j J(B_d)v_i)\).
The following rows list outputs for inputs \(0,\ldots,8\).

| Letter | Next state | Cost |
|---|---|---|
| P | 0 2 4 6 5 7 3 8 1 | 0 1 4 1 3 2 5 5 3 |
| Q | 1 3 5 4 6 2 7 0 8 | 1 3 3 0 1 −1 2 −1 4 |

For a word \(w\) let \(\pi(i)\) be its endpoint from \(i\) and
\(\mu_i\) its unit product. By the product rule the cost sum
is the trace of
\[
             \mu_i^{-1}u_{\pi(i)} J(B_w)v_i .
\]
[Its coefficient of \(z\)](../Proofs/CompassNineSymbol.lean)
equals \(H_{\pi(i)}-H_i\) for \(H=(0,-1,-2,-2,-2,-1,-1,-1,0)\).
This determines the full reading over \(K\).

The nine readings \(u_i A v_i\) determine **any** \(3\times 3\)
matrix \(A\) over \(K\). Indeed \((u_i v_j)(u_j v_i)=1\) for \(i\ne j\),
so the readings on \(2v_j u_j-I\) are \(6\delta_{ij}\).
[`separate`](../Proofs/CompassNineDual.lean) uses the adjugate and
torsion freeness to prove injectivity over the integral ring.
Consequently [`exact_iff`](../Proofs/CompassNineExact.lean) proves
that \(B_w\) and \(X^a I\) have the same first jet at \(z\) iff
all nine starts return, all unit products equal \(z^a\), and
each cost sum is \(4a\).

## The seven-Q obstruction

Add the change in the potential \((2,0,2,0,1,1,2,2,0)\) at each step.
The new P cost is 3 except at 0, where it is zero. The new Q costs are
\((-1,3,2,1,2,0,2,-1,4)\). A return
\(B_w v_P=(-1)^N X^a v_P\) for the polynomial vector
\(v_P=(1,-X,X)^t\) returns to point 0 with cost \(4a\).
[`cost_return`](../Proofs/CompassNineCost.lean) accounts for the
derivative of \(v_P\) itself. If \(R\) counts P's taken at 0, then
\[
                 3N\le 4(a+q)+3R.
\]

Start with a return minimal in the two counts. At \(q=7\) the
[earlier bounds](fold-compass-returns.md) force \(a=7\), \(N\ge19\),
and no nonempty proper closed subwalk in the six-direction path.
Each direction occurs at most twice. The nine points are exactly
[the path displacements modulo three](../Proofs/CompassNineLattice.lean).
A P at point 0 therefore cuts the path into two pieces with both
displacements divisible by three. Each piece contains a Q since a
minimal return begins and ends in Q. The shorter has at most three
steps. [Such a piece is closed](../Proofs/CompassNineSmall.lean)
because no direction occurs three times. This contradiction forces
\(R=0\), hence \(3N\le56\), impossible.
[`eight`](../Proofs/CompassNineEight.lean) proves the minimal case.
[`return_eight` and `faithful_iff_lines`](../Proofs/CompassNineCriteria.lean)
extend the bound to arbitrary returns containing Q and start the finite
line families at \(q=8\).

## Run equations for squares

Subtract 3 from each adjusted P cost and 1 from each adjusted Q cost.
Call the resulting sum from \(i\) on word \(w\) \(W_i(w)\).
Six equal letters preserve every state and phase. A block \(P^6\)
changes only \(W_0\), by \(-18\). A block \(Q^6\) changes only \(W_8\),
by \(+18\). See [`six`](../Proofs/CompassNineResidues.lean).

Take a list of runs \(l\) spelling \(w\). Replace each length \(n\)
by \(n\bmod 6\) to obtain the residual word \(r\). Assign each run to
the unique start taken by its suffix to 0 for P, or 8 for Q.
These distinguished points are fixed by their own letters.
Let \(b_i\) count the removed Q blocks assigned to \(i\) minus the
removed P blocks assigned to \(i\). Use \(\pi\) for the permutation of \(r\).
The finite test `baseTest` asks that \(\pi^2=1\) and that all unit
products on \(rr\) equal \(z^{2(M(r)-1)}\), with exponents reduced modulo three.
The nine equations are
\[
    18(b_i+b_{\pi(i)})=T_i,\qquad
    T_i=1-M(r)+q(r)-W_i(rr).
\]
[`joint_iff`](../Proofs/CompassNineTotal.lean) proves the equivalence.
The key identities are invariance of \(M-q\) under insertion of
six equal letters and \(\sum_i W_i(w)=3(q-p)\).
Summing the equations already forces closure and \(M(w)=h+1\).

As one application, consider \(P^{6a}u\,d^{6b}v\). If the scan on
\(v\) from 0 misses the distinguished point of \(d\), and the scan on
\(u\) from that point misses 0, then at most one pair \(a,b\) works.
The first variable equals \(-T_0/36\) if \(uv\) fixes 0 and
\(-T_0/18\) otherwise, using \(uv\) as the fixed word. The moment fixes
the other. [`two_unique`](../Proofs/CompassNineSlots.lean) needs no
minimality assumption.

## Solving the equations over all nonnegative extensions

Allow another \(6k\) letters independently in each run, with \(k\ge0\).
The initial lengths can include zero. Put
\(D_i=T_i-18(b_i+b_{\pi(i)})\).
Under `baseTest` the two points in an orbit of \(\pi\) have equal
demand \(D_i\). A unit change costs 36 at a fixed point and 18
on a two-point orbit. The [`possible` test](../Proofs/CompassNineDemand.lean)
requires `baseTest`, divisibility of each demand by its unit cost,
and a slot in the orbit of the right type for each nonzero demand
(Q for positive, P for negative).

Each added block affects exactly one orbit. Thus the test is
[sufficient as well as necessary](../Proofs/CompassNineSolve.lean).
Solving each orbit with blocks of a single type gives
\[
           N_{\min}=N+\frac16\sum_{i=0}^8 |D_i|.
\]
The two-point orbits contribute twice to the sum, fixed points once.
Every extra pair of opposite blocks in one orbit costs twelve letters.
[`lengths_iff`](../Proofs/CompassNineSpectrum.lean) proves that a
longer solution exists exactly when some orbit has both types of slot
(`mixed`), assuming feasibility.

### Why there is always room to extend a positive solution

For a word \(u\) with all points fixed and
\(3W_i(u)+p(u)-q(u)=0\) for each \(i\), let \(p_i,q_i\) count
the individual letters assigned to \(i\) by their suffixes.
In particular \(u=ww\) has these properties whenever `joint` holds.
[`pairs_bound`](../Proofs/CompassNineMix.lean) proves
\[
    9\sum_i\min(p_i,q_i)\ \ge\ \min(9p(u),9q(u),|u|).
\]

Here is the certificate behind this inequality. Color a subset of the
starting points, then transport the colors by each permutation.
Charge one error for P at a colored distinguished point or Q at an
uncolored one. If \(S\) is the current set of size \(s\) and \(dS\)
its image after letter \(d\), put
\[
 A_d(S)=\sum_{i\in S}\big(3W_i(d)+p(d)-q(d)\big).
\]
There is an integer function \(F\) on the 512 subsets such that
\[
 F(S)+g(s) \le c(s) A_d(S)+36\,\mathrm{error}+F(dS).
\]
Here \(g=0\) for \(s=0,9\), \(g=6\) for \(3\le s\le6\), and \(g=4\)
otherwise. The multiplier \(c\) is 4 for \(s=1,8\) and 3 otherwise.
The [table and kernel proof](../Proofs/CompassNinePotential.lean)
check both edges at every subset. One way to recover the table is to
start all values at zero and repeatedly lower \(F(S)\) to the minimum
of its old value and the two right sides minus \(g(s)\).
The proof uses only the displayed inequalities.

[Summing around the path](../Proofs/CompassNineCut.lean) cancels
both the potential and the scores. For any proper nonempty coloring
there are at least \(|u|/9\) errors, or \(|u|/6\) for sizes 3 through 6.
Coloring exactly the points with \(p_i\le q_i\) minimizes errors and
gives the claimed bound, including the two constant colorings.
A nonempty such word uses both letters. Applied to \(ww\), this gives
a pair assigned to the same point, hence a mixed orbit in \(w\).

Thus [`spectrum`](../Proofs/CompassNineLifts.lean) characterizes
all **positive** feasible lengths \(n\) exactly by
\[
 \mathrm{possible}(l)\ \land\ \mathrm{mixed}(l)\ \land\
             n\in N_{\min}+12\mathbb N .
\]
[`faithful_iff_templates`](../Proofs/CompassNineCriteria.lean)
uses this classification before the trace test. Only templates with
an even number of slots at least ten, each initial length below six,
are needed. The earlier [shortening bound](fold-compass-pumping.md)
makes each fixed slot count finite.

## An infinite family that survives two first jets

Start with the twelve positive runs
\[
           P^5Q^3P^3Q^3P^3Q^3P^2QPQPQ
\]
and allow **independent** increases by multiples of six in any run.
The [minimum formula](../Proofs/CompassNineCriteria.lean) gives 39.
For \(k\ge0\) put
\[
 w_k=P^{5+6k}Q^3P^3Q^{9+6k}P^3Q^9P^2QPQPQ.
\]
It has length \(39+12k\) and height \(18+6k\).
[`both_tests`](../Proofs/CompassNineBoth.lean) proves that
\(B_{w_k}^2\) and \(X^{2h}I\) agree in value and first derivative
at **both** \(z\) and \(-1\), and the moment equation holds.
Nevertheless they are different polynomial matrices for every \(k\).

* The two growing runs make [opposite contributions](../Proofs/CompassNineExample.lean)
  to the very same state for the cube-root scan.
* At \(-1\) every block of six equal letters has value \(I\).
  The derivative is affine in \(k\) by the product rule.
  [Interpolation](../Proofs/CompassNineSign.lean) reduces the identity
  to two small [integer calculations](../Proofs/CompassNineSignScan.lean).
* For a template of positive P,Q pairs whose Q lengths all avoid
  2 modulo three, the Q gaps between successive P's are always 0
  or 1 modulo three, including across the cyclic boundary.
  [`excludes`](../Proofs/CompassNineGaps.lean) applies the leading
  term obstruction `unsafe_double` to every extension.
  [`exclude_pattern`](../Proofs/CompassNineLimit.lean) applies this
  to the twelve given runs.

[`pattern_lengths`](../Proofs/CompassNineCriteria.lean) shows that the
lengths passing both jets, closure and the moment in this template
are exactly \(39+12k\). The extra jet at \(-1\) removes no lengths
here. The faithfulness criterion includes the leading term filter
before the trace comparison.

## Checks and scope

The `CompassNine` modules were checked individually with Lean 4.36.0
and focused `leanchecker -v` replays. The axiom audits of `return_eight`,
`exact_iff`, `two_unique`, `joint_iff`, `cut_bounds`, `pairs_bound`,
`spectrum`, `both_tests`, `exclude_pattern`, `pattern_lengths`,
`faithful_iff_lines` and `faithful_iff_templates`
list only `propext`, `Classical.choice` and `Quot.sound`.
The number of slots and the Q count in the two criteria remain
unbounded. Neither alternative in `Challenge.lean` is proved here.
