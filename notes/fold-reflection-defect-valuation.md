# Leading transfer terms after the first run cancellations

Use the polynomial turn matrices \(X,Y\) in the
[balanced reflection transfer](fold-reflection-leading-terms.md).
For a cyclic word with both directions, write its transfer
product as \(\prod_i X^{u_i}Y^{v_i}\), with positive cyclic
run lengths. Put \(D=1-r+r^2\). In power series at \(r=0\),
the two spectral projections
\[
Q=\frac{X^2+X+I}{D},\qquad
P=\frac{Y^2+rY+r^2 I}{D}
\]
select the eigenvalues \(-r\) of \(X\) and \(-1\) of \(Y\).
Both have rank one. In fact \(Q^2=Q\), \(P^2=P\),
\(XQ=-rQ\), \(YP=-P\), and \(X^3(I-Q)=I-Q\).
The zero-order part of \(Y(I-P)\) vanishes, so
\(Y^v(I-P)\) is divisible by \(r^v\).

## The term taking every \(Y\) projection

With \(e=u\bmod3\), exact matrix multiplication gives
\[
\operatorname{tr}(P X^u)=
\frac{A_e+(-r)^u r^2}{D^2},
\]
where
\[
A_0=(1-r)^2(1+r^2),\quad
A_1=-(1-r)(1+r^2),\quad
A_2=r(1-r)(1+r^2).
\]
Thus the scalar has order zero for \(e=0,1\) and order one
for \(e=2\). The respective leading coefficients are \(1,-1,1\).
Call an \(X\) run defective when \(e=2\), and let \(d\) be
the number of defective runs. Taking the \((-1)^{v_i}P\)
part at every \(Y\) position gives a product of these
scalars, because \(P\) has rank one. Its order is \(d\)
and its leading sign is \((-1)^{\sum v_i+\#\{i:u_i\equiv1\}}\).

## Which other terms can meet that order

For each \(Y_i\), let \(a_i\) be the number of defective
neighboring \(X\) runs at its two ends. For the cycle of one
\(X\) run and one \(Y\) run, count both ends. Choose a
set of \(Y\) positions to use their complementary summands.
They cost \(\sum v_i\) over the selected positions. They
can remove the scalar from a defective run only if at
least one of the two adjacent \(Y\) positions is selected.
An unaffected defective run still contributes order one.

Suppose \(v_i\ge a_i\) for all \(i\). No choice gives
order below \(d\), and a choice can meet \(d\) only if
every selected \(v_i=a_i\) and no defective run has both
neighbors selected. There is at least one unselected
position in any such choice since selecting every position
would either count a defect twice or choose a position of
cost at least one with no defect to remove.

Every maximal cluster of consecutive selected positions
then has length at most two. To see this, an interior
position of a longer cluster would see two nondefective
runs and would have \(a_i=0<v_i\). The local leading
scalars can be calculated from \(P(0)\), the zero-order
parts of \(X^e(I-Q)\), and the constant term of
\(Y(I-P)/r\). Relative to the term taking every \(Y\)
projection, the weights of the clusters are:

- A single \(Y\) of length two between two defects has weight zero.
- A single \(Y\) of length one between a defect and a run of residue
  zero has weight zero. If the other residue is one, the weight is minus one.
- Two consecutive selected \(Y\)'s both have length one.
  Their two outer neighbors are defects and their shared \(X\)
  run has residue zero or one. The relative weight is minus one
  for residue zero and zero for residue one.

The coefficient at order \(d\) is the all-projection
leading sign times the sum of the products of these
cluster weights over allowed choices, including the empty
choice of weight one. The local scalars in the table
are verified by exact integer matrix products in the replay.

## All-length exclusion

If every \(v_i\ge2\), the weak bound holds. A selected
cluster that could contribute at order \(d\) would be
a single length-two run between defects. Its weight
vanishes. The coefficient at order \(d\) is therefore
the nonzero all-projection leading sign. The original
trace is \(r^{-W/3}\) times the transfer trace, with
\(W=\sum_i(u_i+2v_i)\). If there are \(k\) pairs of runs,
then \(W\ge3k+d\) and \(d\le k\), giving \(d<W/3\).
Thus the original Laurent trace has a nonconstant term.
Inverting the Laurent variable exchanges the two directions.
Every trace-one candidate consequently has a singleton
run in both directions.

The weak-bound coefficient can cancel with singleton runs.
For \((u_1,u_2)=(2,1)\) and \((v_1,v_2)=(1,5)\), the
all-projection term cancels against the tied length-one
selection. Direct multiplication gives a trace different
from one. When \(v_i<a_i\), some alternative terms can
have order below \(d\), which requires a further analysis.

## The lower bound for arbitrary mixed run lengths

With at least two pairs of runs, consider a maximal cluster
of selected \(Y\) positions. If it has length \(\ell\), it
affects \(\ell+1\) consecutive \(X\) runs. The net cost is
the sum of its selected \(v_i\)'s minus the number of
affected defects. This cost is at least minus one,
and it equals minus one exactly when every selected length
is one and every affected \(X\) run is a defect.
The affected runs of distinct clusters are disjoint.

Call a position eligible when it has \(v_i=1\) and two defective
neighbors. Let \(m\) be the maximum size of an independent
set of eligible positions in the cyclic order. The maximum
possible number of negative-cost clusters is exactly \(m\).
Shrinking each negative-cost cluster to one position
produces an independent set, and choosing an independent
set produces separated eligible singletons. The term
selecting every position has order at least \(\sum_i v_i\).
It cannot meet \(d-m\): equality would require every
\(v_i=1\), every \(X\) run defective, and \(m=0\),
which is impossible with at least two run pairs.

It follows that \(d-m\) is a universal order bound. Its
coefficient is the all-projection sign times the signed
sum over choices with exactly \(m\) negative-cost clusters
and no positive-cost cluster. To calculate the local
weights, put \(A_e=(X^e(I-Q))(0)\) for this paragraph
and \(K=(Y(I-P)/r)(0)\). Both \(A_2K\) and \(KA_2\)
are idempotent. Thus the following scalar list for
arbitrarily long clusters follows by testing whether
each side of the exceptional factor is empty:

- A negative-cost cluster has raw scalar one.
- A zero-cost cluster with one length-two \(Y\) and
  all \(X\) residues two has raw scalar zero.
- Any other zero-cost cluster has all \(Y\) lengths one
  and one nondefective \(X\) run. Its scalar is minus one
  if that residue is zero in the interior or one at an
  endpoint, and zero otherwise.

Multiply each raw scalar by
\((-1)^{\sum v_i+\#\{\text{affected }X\text{ with residue }1\}}\)
to get the weight relative to the all-projection term.
These weights are proved by the displayed idempotence and
the explicit small matrix products in the replay. When the
resulting coefficient is nonzero, \(d-m\le d<W/3\) still
excludes trace one. It can cancel, which requires tracking
higher orders.

## Cutting at longer runs

Fix any nonempty set \(J\) of positions with \(v_i\ge2\).
Write \(\beta=d-m\), and let \(F_J\) be the trace with all
designated \(Y^{v_i}\) replaced by \((-1)^{v_i}P\). Then
\[
 \operatorname{tr}\Bigl(\prod_i X^{u_i}Y^{v_i}\Bigr)
 \equiv F_J\pmod{r^{\beta+\alpha}},\qquad
 \alpha=\min_{i\in J}\max(1,v_i-2).
\]
A proper selected cluster that contains cut \(i\) has
cost at least \(v_i-2\), since its other selected runs
have length at least one and it affects at most one more
defect than its number of selected runs. All the other
negative-cost clusters save at most \(m\). For \(v_i=2\),
the tied zero-cost cluster has zero local scalar by the
preceding table, raising its order to at least \(\beta+1\).
The term selecting every position has order at least
\(\sum_i v_i\ge d+v_i-1\), which also suffices.

The projectors factor \(F_J\) into scalars. In fact
\[
 DP=ab,\quad a=(1,r,-1)^{\mathsf T},\quad b=(1,r,r).
\]
For the transfer segments \(T_j\) between the cuts,
\[
 F_J=(-1)^{\sum_{i\in J}v_i}\prod_j\frac{bT_j a}{D}.
\]
At \(r=-1\), both turn matrices are signed permutation
matrices and the entries of \(a\) and \(b\) are all units
in \(\mathbb Z\). Each numerator is therefore a sum of
three signs and is odd. The product has a finite order,
which the congruence determines when that order is below
\(\beta+\alpha\). The earlier cancellation fixture
\((u,v)=((2,1),(1,5))\) has \(\beta=1\).
Cutting at length five gives order two and an error of
order at least four.

For a single distinguished run of length \(v\), put
\(L=W-2v\). Its segment numerator has degree at most
\(L+2\). The term using the complementary projector has
order at least \(v\). Thus if \(v>L+3\), the transfer
trace has a nonzero term at order at most \(L+2<W/3\).
This excludes trace one for an arbitrarily long run that
satisfies this inequality, in either direction.

If some \(v_i\ge2\), the coefficient at the potential
order \(p\beta\) of a periodic power is the \(p\)-th power
of the original potential coefficient. Repeat the cuts
along the periodic word. The maximum independent savings
split at any such noneligible position, giving \(pm\),
and the product of the cut numerators repeats \(p\)
times. The congruence applies to the periodic word with
error order at least \(p\beta+1\). Trace one requires a
run of length two modulo three in both directions, so
this leading-coefficient power test repeats the same
cancellation on the remaining candidates.

These are paper arguments. The exact Python replay checks the
polynomial projections and local scalars, 289 transfer traces
under the weak bound, 315 traces at the universal bound, and
the cut congruences.

```sh
python3 -B notes/fold-reflection-defect-valuation.py
```
