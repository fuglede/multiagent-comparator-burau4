# A finite exact search for the seven-gap three/two connector

The seven-gap three/two overlap is
\(w=\Delta z^{-c}+d\Delta z^r-d^2\), where \(d=-1-z-z^{-1}\),
\(\Delta=1-d^2\), and \(r,c\) are the two phase differences.
The [finite-line reduction](fold-seven-gap-three-two-affine-exceptions.md) uses finite affine support patterns
for rewritings of \(F=(z-1)^2w\) with the same Laurent norm
\(N(F)=F\bar F\). A closer look at one-dimensional projections
bounds the exceptional pairs. Throughout, the opposite-phase
line \(r+c=0\) is covered by its [separately reviewed exact proof](fold-seven-gap-three-two-opposite-phases.md).

## Laurent irreducibility along a line

Parameterize a rational affine line of phase pairs containing an
integer point by
\((r,c)=(r_0+a m,c_0+b m)\), with \(r_0,c_0,a,b\in\mathbb Z\)
and \((a,b)\ne(0,0)\).
The line polynomial, allowing covers in both independent variables,
is
\[
 W_M=\Delta(Z^M)Z^{-M c_0}X^{-M b}
  +d(Z^M)\Delta(Z^M)Z^{M r_0}X^{M a}-d(Z^M)^2,\qquad M\ge1.
\]
Outside the opposite-phase line itself, it is irreducible and
nonreciprocal in the Laurent ring over \(\mathbb C\). Extra
independent Laurent variables preserve these properties.

First assume the three \(X\)-exponents \(-Mb,Ma,0\) are distinct.
If \(0\) is an extreme, choose a root above \(z=i\), a simple
zero of \(\Delta\). The coefficient of exponent zero has valuation
zero and the other two coefficients have valuation one.
If \(0\) is between the extremes, choose a root above a primitive
third root, a simple zero of \(d\). The endpoint valuations are
zero and one, and the interior valuation is two. Covers
\(z=Z^M\) preserve the multiplicities at nonzero roots. In either
case, after a monomial shift and possibly reversing the
\(X\)-variable, the polynomial is Eisenstein.

When \(a=0\), the moving coefficient is \(\Delta Z^{-Mc_0}\)
and the constant is \(d\Delta Z^{Mr_0}-d^2\). A simple root
above \(z=i\) gives valuations one and zero. When \(b=0\),
the moving coefficient is \(d\Delta Z^{Mr_0}\) and the constant
is \(\Delta Z^{-Mc_0}-d^2\), with the same valuations.

When \(a=-b\ne0\), put \(k=r_0+c_0\). The moving coefficient
is \(\Delta Z^{Mr_0}(d+z^{-k})\). If \(4\nmid k\), valuations
at a root above \(i\) are again one and zero. If \(4\mid k\)
and \(k\ne0\), pick a simple root of \(d+z^{-k}\) at which
\(d\Delta\ne0\). To see such a root exists, invert \(z\) if
needed and put \(u=|k|\ge4\). The polynomial obtained by
multiplying \(d+z^u\) by \(z\) is
\(z^{u+1}-(1+z+z^2)\). A repeated root \(\alpha\) would satisfy
\[
 (u-1)\alpha^2+u\alpha+u+1=0.
\]
The roots of this quadratic are conjugate, with
\(|\alpha|^2=(u+1)/(u-1)>1\).
It also gives \(1+\alpha+\alpha^2=-(2+\alpha)/(u-1)\) and
\(|2+\alpha|^2=3\), too small for \(1+\alpha+\alpha^2=\alpha^{u+1}\).
Thus all roots are simple. No root vanishes at \(d=0\);
among zeros of \(\Delta\), only \(i,-i\) can be roots, and
the degree is at least five. Eisenstein applies at any of the
remaining roots. The case \(k=0\) is exactly the separately
excluded opposite-phase line.

In all cases the coefficients have content one over the base
Laurent ring in \(Z\): \(d^2,\Delta\) are coprime in the
three-term case; for constant \(r\) or \(c\) the grouped
coefficient is nonzero whenever the moving coefficient is zero;
for constant sum, \(d+z^{-k}\) never vanishes with \(d\).
Gauss therefore gives irreducibility over the Laurent ring.
For nonreciprocity, compare the two outer \(X\)-coefficients.
They have different valuations on the inversion-stable set
above \(d=0\) or \(\Delta=0\), using in the third-root case
the valuations zero and one above \(d=0\). In the fixed sum
case use the roots above \(i,-i\) even for \(4\mid k\):
one coefficient has positive valuation at both and the other
valuation zero. An associated reciprocal would exchange
the endpoints with only a scalar or monomial shift, preserving
those valuations, which is impossible.

## Zero-dimensional support patterns

Repeat the finite-line proof for a spectral replacement \(Y\)
with \(N(Y)=N(F)\) that is associated to neither \(F\) nor \(\bar F\).
Its actual equality pattern gives an affine rational system in
the support exponents of \(Y\) and the two phase differences.
A full two-dimensional projection is impossible by the previous
independent-variable irreducibility. A one-dimensional projection
other than \(r+c=0\) is impossible by \(W_M\): choose the line
parameter as one free variable and the remaining free support
positions as auxiliaries, clear all denominators, and lift the
norm identity into the Laurent UFD. The lifted \(F\) again has
one nonreciprocal factor with multiplicity one, plus reciprocal
cyclotomic factors of the multiplier. By unique factorization
\(Y\) is a signed monomial times \(F\) or \(\bar F\), even after
specialization. An initially rational shift is integral in the
specialized identity because both nonzero supports have integral
exponents.

For phases off the opposite-phase line the support system
therefore projects to a single pair. There is a uniform bound on
that pair. The three coefficient blocks of \(F\) are supported
in \([-c-2,-c+4]\), \([r-3,r+5]\), and \([-2,4]\), and each
coefficient position is an affine form with constant in
\([-3,5]\) and phase vector one of \((0,-1),(1,0),(0,0)\).
Comparing two differences of exponents from the equal norms
gives rows
\[
 A_i e+B_i r+C_i c=D_i
\]
where \(e\) denotes the support positions of \(Y\),
\(\|A_i\|_2\le\sqrt8\), \(|B_i|,|C_i|\le2\), and
\(|D_i|\le16\). The bound on \(A_i\) follows since it is a
difference of at most two vectors of the form \(e_j-e_\ell\)
in coordinate-symbol notation.

If \(t\) is the number of support positions, then
\(s=\operatorname{rank}A\le t-1\) since simultaneous translation
of all positions leaves their differences unchanged. As the
phase projection is a point, the columns \(B,C\) add rank two.
Take \(s\) independent columns of \(A\), include \(B,C\), and
take independent rows yielding a square subsystem. Replace the
remaining \(A\)-column variables by their absorbed contributions
to those first \(s\) columns. By Cramer's rule, the unique
phase values have integer numerators with absolute value at
most \(17^{s+2}\), as each numerator row has Euclidean norm
at most \(\sqrt{8+4+256}<17\). Their common determinant is
a nonzero integer. If the three block intervals are disjoint,
the squared coefficient norm is \(4+10+6=20\), so \(t\le20\).
Exactly one overlap contributes twice the cross-correlation
of the two overlapping blocks. The exact coefficient replay
bounds this squared norm by 28, hence \(t\le28\).
If at least two pairs of blocks overlap, two of the inequalities
\(|c|\le6, |r|\le7, |r+c|\le7\) hold. They force
\(|r|,|c|\le14\), which is already covered by the finite scan.
Thus possible multiple nonreciprocal factors outside this
small box and off the opposite-phase line require
\(\max(|r|,|c|)<17^{29}\), with the stronger bound
\(<17^{21}\) when there is no overlap.

The [bound for noncyclotomic reciprocal factors](fold-seven-gap-three-two-reciprocal-bound.md)
is \(2^{40}\). The common-root theorem alone also shows
finiteness without this quantitative result: on each non-diagonal
line the line polynomial and its reciprocal are coprime in a
two-variable Laurent ring, so have finitely many common zeros;
each non-root-of-unity value of \(z\) with a prescribed line
coordinate \(X=z^m\) gives at most one integral \(m\).
The only cyclotomic factor is the simple \(\Phi_7\), and it
cannot stand alone as an axis coordinate. Unit axis coordinates
are already excluded. Thus outside a finite explicit phase box
there is no identity square in this split, irrespective of the
free simple phases and both arbitrary arcs.

A bounded direct factorization search checked all 18,625
pairs in the representative half of the phase box of radius 96.
For the symmetry, entrywise Laurent inversion sends \(A\) to
\(A^{-1}\), fixes \(S\), and conjugates \(T\) by
\(\operatorname{diag}(z,z,1)\), which commutes with \(A,S\).
Undo that simultaneous conjugation to reverse all phases and
all interior powers.
All splits failed a [local norm test](fold-seven-gap-three-two-finite-search/local-factors.md), the exact global norm test, the seventh-factor
test, or the unit-coordinate theorem. The only reducible overlaps
other than the known diagonal family, after removing a solitary
seventh cyclotomic factor, occurred at \((1,-7),(2,2),(3,0),
(4,-9),(4,-7),(9,3),(11,-16)\) and their reciprocal mates.
The remaining part of the theoretical box needs further exclusions.

## Decision at an individual phase pair

At each pair, [two Laurent poles and the plane-entry span](fold-seven-gap-three-two-finite-search/fixed-pair.md)
reduce the problem to finitely many exact axis and arc checks, even
with the other phases and both interiors unrestricted. This supplies a
decision procedure for the three/two split. The full bounded search
remains to be completed.

The replays use Python, python-flint 0.8.0, and SymPy 1.13.3.
The coefficient and pole controls check the exact mechanisms and
recover known simple/trivial arc factorizations. The phase scan
checks the box of radius 96.

    python3 -B notes/fold-seven-gap-three-two-finite-search/check.py
    python3 -B notes/fold-seven-gap-three-two-finite-search/scan_pairs.py 96

The solve_pair.py checker takes a single phase pair. The scan's
--solve option recovers arcs at any surviving pair, and --r-start
and --r-stop select an interval of rows for a split run.
