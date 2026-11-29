# Winding number constraints on the folding kernel

Draw a folded word of zero exponent sums as a closed
unit-step grid path. Let \(p_{x,y}\in\mathbb Z\) be its
signed winding number about the unit cell with lower-left
corner \((x,y)\). The finitely supported distribution
records the oriented path boundary, with positive winding
counterclockwise. For an integral Burau kernel word,
\[
\sum_{\substack{x\equiv r,\ y\equiv s\pmod d}}p_{x,y}=0
\qquad(d=2,3,\ 0\le r,s<d).
\]
The same distribution has all ordinary mixed moments of
total degree at most two equal to zero.

## A scalar plus a rank-one term

In the normalized frame put \(\lambda=-t\) and
\(s=t+t^{-1}\). With \(C=[b,a]\), write the normalized
matrix as the square of \(BAS\). Its rank-one formula is
\[
BAS=\lambda^{-1}I+(1-t)N,\qquad
N=\begin{pmatrix}s&0&s/\lambda\\0&0&0\\\lambda&0&1\end{pmatrix},
\qquad N^2=(s+1)N.
\]
Equivalently,
\[
\rho(C)=\lambda^{-2}I+(\lambda^4-\lambda^{-2})\Pi,\qquad
\Pi=\frac{N}{s+1}.
\]
Here \(\Pi\) projects to \(v=(s/\lambda,0,1)^\mathsf{T}\)
for the form \(\operatorname{diag}(1,1,s)\).
There is also an integral formula for \(\rho(C)\) with
coefficient \((t-1)(1+t^3)t^{-1}\) multiplying \(N\).
[Laurent matrix identity](../Proofs/CommutatorAxis.lean)

At \(t_0=1\) or at a primitive sixth root, \(\lambda^6=1\),
the projector is regular and \(\rho(C)\) is scalar.
Its logarithmic derivative \(t_0\rho(C)'(t_0)\rho(C)(t_0)^{-1}\)
is \(-2I+6\Pi(t_0)\). For a conjugate of \(C\), derivatives
of the conjugator cancel since \(\rho(C)(t_0)\) is scalar.
Logarithmic derivatives then add on all closed grid paths.
Indeed, any such path is a product of conjugated oriented
unit cell boundaries, since filling the grid cells gives
a simply connected plane. Signed multiplicities in the
product are the winding numbers, since the cell chain
with the given finite boundary is unique. A positive
cell boundary is a conjugate of \(C^{-1}\). Conjugator
matrices at \(t_0\) are determined up to scalar by the
two exponents of the path to the cell. The commutators
of their two generators specialize to scalars.

At \(t_0=1\), the four possible conjugate lines have
vectors
\[
(-2,0,1),\quad(2,0,1),\quad(0,-2,-1),\quad(0,2,-1).
\]
The four projectors sum to \(4I/3\). Their differences
span three dimensions. For a linear combination of the
projectors to be scalar, the first two coefficients must
agree by the \((0,2)\) entry, the last two must agree by
the \((1,2)\) entry, and all four must agree by comparing
the first two diagonal entries. Thus the first derivative
vanishes if and only if the four residue totals coincide.

At a primitive sixth root, \(s=1\) and
\(AB=\lambda^{-1}BA\), \(A^3=B^3=I\). The nine matrices
\(A^iB^j\) are a basis of distinct simultaneous
eigenvectors under conjugation by \(A\) and \(B\).
In this basis \(\Pi\) has a nonzero coefficient at
every character. Its diagonal is proportional to
\((1,0,1)\), whose three-point Fourier coefficients
are nonzero. On each of the other two cyclic diagonals
it has a single nonzero entry, which also has every
Fourier coefficient nonzero. Thus a sum of conjugate
projectors has no traceless part exactly when the nine
residue totals are equal. At both roots the total signed
winding is zero for an integral kernel word by the
[checked Heisenberg test](../Proofs/Heisenberg.lean).
The equal residue totals are therefore all zero.

## Mixed moments from height shears

A horizontal edge of sign \(m\) starts at
\((x,y)\) and has left endpoint \((u,y)\), where
\(u=x-\mathbf{1}_{m<0}\). The basis change \(a\mapsto ab^k\)
fixing \(b\), for any integer \(k\), puts its pivot at
height \(y+ku\). For a negative edge, the preceding
\(b^{-k}\) makes precisely the left-endpoint correction.
Each of these changes preserves the kernel by composition
of the checked Nielsen moves and a conjugation.

The [checked raw height moments](fold-raw-height-moments.md)
for the sheared word imply \(\sum m(y+ku)^j=0\) for
\(0\le j\le3\) and every integer \(k\). Every coefficient
in \(k\) vanishes. Thus the horizontal signed edge
distribution has zero mixed moments through degree three.
The horizontal boundary at height \(y\) is
\(p_{u,y}-p_{u,y-1}\). Summing against \(u^\alpha y^\beta\)
gives the cell sum against
\(u^\alpha(y^\beta-(y+1)^\beta)\). For \(\beta\ge1\)
these differences span the polynomials in \(y\) of
degrees through \(\beta-1\). This gives the claimed cell
moments of total degree at most two.

In particular, a half-turn \(V\tau(V)\) allows two
additional explicit cubic tests on the first half.
If \(V\) ends at \((X,Y)\), put \(D=2y-Y\) and
\(E=2u-X+1\) at its horizontal edges. The usual centered
cubic is \(\sum mD^3\). The changes with \(k=1,-1\)
give \(\sum m(D+E)^3\) and \(\sum m(D-E)^3\).
The sum \(\sum mE^3\) is zero since it counts each
horizontal position between the endpoints once, with
sign, and the cubic is odd about their midpoint.
Subtracting and adding the sheared cubics proves the
two necessary tests \(\sum mD^2E=\sum mDE^2=0\).

## Small support consequence

If the nonzero cells are distinct modulo six, view
each cell as an edge of a simple bipartite graph between
its residue pairs modulo two and modulo three. The
weights have zero sum at every vertex. Each vertex used
by the support has at least two incident edges. With
at most five edges, the support must be a single
four-cycle. Its weights alternate with equal absolute
value. The first moment would equate the centers of
the two positive and two negative cells. The quadratic
moments then equate the outer products of their two
centered difference vectors, forcing those vectors
to agree up to sign. The two unordered pairs would be
equal, contradicting distinct cells. Consequently any
nonzero winding support distinct modulo six has at
least six cells.

For a half-turn the winding is invariant under central
reflection about \((X/2,Y/2)\) in cell-center coordinates.
With six or seven supporting cells there are three
nonzero antipodal pairs, with a possible fixed central
cell. The quadratic moment equation is a nonzero-weight
linear dependence of the three matrices \(v_i v_i^\mathsf{T}\)
for the vectors from the center to one member of each
pair. Three distinct projective directions give independent
matrices by the degree-two Vandermonde determinant.
If exactly two directions occur, the singleton direction
cannot have nonzero weight in a dependence. Hence the
three pairs must lie on a single line.

Along a lattice line there are at most six residue pairs
modulo six, so seven distinct residues are impossible.
With six distinct residues every position modulo six on
that line is used once. Central reflection has the form
\(k\mapsto K-k\) in a primitive integer coordinate along
the line. Exactly one residue modulo three is fixed.
If \(K\) is odd, the two supporting cells in that residue
are exchanged and have equal weights, contradicting their
zero residue total. If \(K\) is even, both corresponding
residues modulo six are fixed, so each of those two cells
would be fixed by central reflection. This is impossible
for two distinct cells. Thus the half-turn support has at
least eight cells when its residues modulo six are distinct.

The grid reduction and support argument are paper proofs.
The replay checks the full original Artin derivatives
at both roots, the boundary formula, and five shears
on 215 folding words. A translated difference of unit
cells six steps apart satisfies both residue tests and
has nonidentity Laurent matrix.

```sh
lake build Proofs.CommutatorAxis
(ulimit -s unlimited && lake env leanchecker Proofs.CommutatorAxis)
python3 -B notes/fold-winding-residues.py
```
