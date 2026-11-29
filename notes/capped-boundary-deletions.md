# Deleting each of the four boundary meridians

In the free basis of the [three complementary triple twists](capped-boundary-push.md),
write the generators as \(x,y,z\). The four peripheral elements are
\(x,y,z,(xyz)^{-1}\). The corresponding deletion homomorphisms send
one of \(x,y,z\) to one, or replace \(z\) by \((xy)^{-1}\).
The algebraic reductions apply to these explicit maps.

Each deletion kernel contains a peripheral word and a conjugate of
that word which do not commute. Free groups are commutative-transitive
on nontrivial elements, so any nonidentity \(w\) fails to commute with
at least one of the two. If \(w\) is in a normal subgroup, its
commutator with that peripheral word or conjugate is still in the
subgroup, is nontrivial, and lies in the deletion kernel. Applying
this to the integral matrix kernel and then to each accumulated
intersection proves that a nontrivial kernel survives all four
conditions. Conversely a nontrivial word satisfying the conditions
and the integral matrix identity supplies a witness.
[Lean reduction](../Proofs/CappedBoundaryDeletions.lean)

## Exact deletion lattices

For a cyclic template and one of the first three deletions, merge
equal neighboring colors and add their exponent forms, including
at the cyclic boundary. A nonempty alternating free product is
trivial only at points where some current exponent form is zero.
Branch on those exact affine hyperplanes, remove vanished runs,
and merge neighbors again. The empty template gives a solution
lattice. Reject each lattice on which a required original
syllable is identically zero. Iterate the search for all three
colors. The run exponent forms are integral throughout.

For the fourth deletion use the faithful projective action of \(J,K\)
from the two-color calculation. With \(t=s^6\), use the determinant-one
lifts
\[
  J_0=\begin{pmatrix}s^{-9}&s^{15}-s^9\\0&s^9\end{pmatrix},\qquad
  K_0=\begin{pmatrix}s^9&0\\s^{-9}-s^{-15}&s^{-9}\end{pmatrix},\qquad
  L_0=(J_0K_0)^{-1}.
\]
The eigenvalues are \(s^{\pm9},s^{\pm9},s^{\pm6}\), respectively.
Thus a power of each factor has two monomial modes. Clearing the
projector denominators and combining equal degrees gives an exact
Laurent test for the fourth deletion. Expand after restricting to
the exponent lattice so equal slopes combine during multiplication.
The same procedure then tests the original three-by-three matrices.
Fixing the exponent parities allows the value and derivative at
minus one to reduce the integral search first.

Cyclic rotations and inversion of words preserve the four
conditions. Cyclic relabeling permutes \(x,y,z\) and sends \(xyz\)
to a conjugate. Reversal of the color order accompanied by
negation of every exponent sends that peripheral word to its
inverse and corresponds to inverting the Laurent parameter.
These symmetries justify the template quotient used in the replay.

## Circulation bases for the first three deletions

For each projection onto two colors, retain the original syllable
indices in every cyclic run. A merged run carries the union of the
indices of its two constituents. A trivial projected word can always
remove a run whose signed exponents sum to zero. Otherwise the
remaining alternating nonzero runs form a nontrivial cyclic word.
A run with one original index cannot vanish because all input
exponents are nonzero. Continue until the empty word, recording
each removed index set as a block in the partition of its color.
Conversely the block-sum equalities for any such removal schedule
make the projected word trivial. Memoization by the remaining
cyclic runs avoids repeating schedules that give the same partitions.

Each original color occurs in two projections, so a combined choice
supplies two partitions of that color's positions. Make a bipartite
multigraph with one vertex for each block on each side. Its edge at
syllable position \(i\) joins the two blocks containing \(i\). Orient
all edges from the first partition to the second and place the signed
exponent \(n_i\) on edge \(i\). The vanishing block sums are exactly
flow conservation at every vertex, with the equations on the second
side negated. Each color is independent in this construction.

Use the lexicographically greedy spanning forest. Each nonforest
edge gives a signed cycle on its unique forest path, with coefficient
one on that edge. Subtracting the signed exponent on every nonforest
edge times its cycle leaves a circulation on a forest, hence zero
by removing its leaves. The cycle basis therefore spans the full
integral solution lattice. A position is zero on the whole lattice
exactly when it lies on no fundamental cycle. If every position is
covered, integer combinations with no zero coordinates exist, since
there are only finitely many coordinate hyperplanes to avoid.

The nonforest coordinates are the free columns for the ordered
incidence equations. Their cycle vectors have zero entries in all
other free columns. The greedy pivot columns and these vectors
therefore depend only on the equation space, which allows exact
deduplication of the combined lattices. Distinct lattices may still
be contained in one another, and the implementation keeps them.

The native enumerator obtains 2,146 lattices on 16,409 templates of
length 22 and 5,027 lattices on 30,724 templates of length 23. At
length 16 it agrees with the separate equation-branch solver on all
396 templates, including the 15 lattices. At length 22 the native
counts agree template by template with the earlier replay except
for `0101020101202010201202` and `0101210210201012102102`.
Each has one additional contained lattice, so the two solvers give
the same union on both templates. The length-23 count
describes the first three deletions. The fourth deletion and the
Laurent identity still require the subsequent exact tests.

~~~sh
c++ -O3 -std=c++17 notes/capped-boundary-colors.cpp -o /tmp/capped-boundary-colors
c++ -O3 -std=c++20 notes/capped-boundary-circulations.cpp -o /tmp/capped-boundary-circulations
/tmp/capped-boundary-colors 16 > /tmp/capped-boundary-patterns-16.txt
/tmp/capped-boundary-circulations < /tmp/capped-boundary-patterns-16.txt > /tmp/capped-boundary-lattices-16.txt
python3 -B notes/capped-boundary-circulation-check.py /tmp/capped-boundary-patterns-16.txt /tmp/capped-boundary-lattices-16.txt
/tmp/capped-boundary-colors 23 | /tmp/capped-boundary-circulations > /tmp/capped-boundary-lattices-23.txt
~~~

## Rank and cubic exclusions through fifteen syllables

The first three deletions leave no families through twelve
syllables when all three colors appear at least three times.
The latter bound holds for every cyclically reduced nonempty
integral kernel word by the two-color argument. At thirteen through fifteen
syllables the exact lattice calculation gives the
following exponent families. Colors zero, one, and two mean
\(x,y,z\), and all displayed positions must be nonzero.

| Color pattern | Exponents |
| --- | --- |
| `0101210121202` | \((-c,b-a,c,-b,-d,b,-c,-b,d,a,-d,c,d)\) |
| `01012020101202` | \((-c,-a,c,a,-d,-c,d-b,c,-a,-c,a,b-d,c,d)\) |
| `01012020101202` | \((-c,-a,c,a+b,-d,-c,d,c,-a-b,-c,a,-d,c,d)\) |
| `010102010121202` | \((-d,-a-b,c+d,a,-c,-e,c,-a,-c-d,a,e,b,-e,d,e)\) |
| `010102020101202` | \((-d,b,a+d,-b,-a,-e,-d,e-c,a+d,b,-a-d,-b,c-e,d,e)\) |
| `010102020101202` | \((-d,-b,-c,a+b,c+d,-e,-d,e,-c,-a-b,c,b,-e,d,e)\) |

The following arguments use the projective row-update matrices
\(T_x,T_y,T_z\) in the three axes frame. On balanced words their
products agree with those of the original matrices. A nontrivial
power of a generator is the identity plus a nonzero rank-one
map whose image is its axis.

For two such powers \(A,B\), denote their projectors by \(P,Q\).
The range of \([A,B]-I\) is the range of \(PQ-QP\), since
\([A,B]-I=(AB-BA)A^{-1}B^{-1}\) and the two power factors are
nonzero scalars. If the two axes and the two covectors are
independent and both cross pairings are nonzero, this range is
exactly the span of the two axes.

At thirteen syllables let \(U=T_x^{-c}\), \(W=T_z^{-d}\),
\(R=T_y^b U T_y^{-b}\), and \(H=T_y^a\). Free multiplication
rewrites the template as
\[
 U H^{-1}[R^{-1},W]H (W U W^{-1})^{-1}.
\]
Identity would give \([R^{-1},W]=H[U^{-1},W]H^{-1}\).
The required two-axis and two-covector independence and the
cross pairings hold at \(t=1\) for the projectors, where the
conjugating power specializes to one. Comparing the two ranges
therefore gives
\[
 \langle T_y^b e_x,e_z\rangle
   =\langle T_y^a e_x,T_y^a e_z\rangle.
\]
The \(x,z\) coordinates are unchanged by \(T_y\), so membership
of \(e_z\) in the right plane forces \(T_y^a e_z=e_z\).
The off-diagonal entry in row \(y\), column \(z\) of any
nonzero power is nonzero. This contradicts \(a\ne0\).

Both fourteen-syllable families give
\[
 [U V U^{-1}S,\ W U R U^{-1}],
\]
where \(U\) is a nonzero \(x\)-power, \(V,S\) are nonzero
\(y\)-powers, and \(W,R\) are nonzero \(z\)-powers. For the
first lattice the exponents of \((U,V,S,W,R)\) are
\((-c,-a,a,-d,d-b)\), and for the second they are
\((-c,-a,a+b,-d,d)\). The first factor is a product of two
rank-one updates on the axes \(Ue_y,e_y\). The axes are
independent because \(U\) adds a nonzero \(x\) coordinate to
\(e_y\). The two covectors are independent too, since
\(U^{-1}\) adds a nonzero multiple of the \(x\) covector to
the \(y\) covector. Subtracting the identity from this product
has range the full \(x,y\) plane. Indeed for updates
\(I+u f\) and \(I+v g\) the difference is
\(u(f+f(v)g)+v g\), whose two covectors stay independent.

If the commutator vanished, the second factor would preserve
that plane and hence the \(x\) line in the \(x,z\) coordinate
plane. In the two-color ping-pong argument, the covector of
slope zero has constant backward code \(J,J,\ldots\). Its
projective stabilizer is \(\langle J\rangle\), by the same
peeling argument as for the period-two slopes. Hence the
stabilizer of the \(x\) line is the cyclic \(x\)-subgroup.
The second factor \(W U R U^{-1}\) is a reduced two-color
word outside that subgroup, a contradiction.

For the pattern `010102010121202`, the cubic coefficient of
entry \((3,3)\) at one is \(bde\). For the calculation, multiply
the formal exponentials of the three letters in template order.
The first three deletions make every term supported on fewer
than three letters vanish. At degree three only the six
ordered triples of different colors remain. Evaluate them
at the matrix derivatives \(L_i\). The three factors \(b,d,e\)
are among the required nonzero exponents.

For the first lattice of `010102020101202`, put
\(U=T_x^{-d}\), \(L=T_x^{a+d}\), \(V=T_y^b\),
\(W=T_z^{-e}\), and \(R=T_z^{e-c}\). The word is
\([U[V,L]U^{-1},WUR U^{-1}]\). The first factor minus
the identity has full range in the \(x,y\) plane. The second
factor violates its cyclic stabilizer by the fourteen-syllable
argument. For the second lattice put \(U=T_x^{-d}\),
\(L=T_x^{-c}\), \(V=T_y^{-b}\), \(H=T_y^{a+b}\), and
\(W=T_z^{-e}\). The word is \([U(VLH L^{-1})U^{-1},[W,U]]\).
Again the two rank-one updates in the first factor have
independent axes and covectors, and the second factor is a
reduced two-color word outside the cyclic stabilizer.

## Conditions through degree five at sixteen through twenty syllables

Use the complete associative power series on letters \(X,Y,Z\).
Write the template product as \(\prod_i\exp(n_i X_{c_i})\).
The first three deletions imply that every nonconstant term
with fewer than three distinct letters has zero coefficient.
Denote the homogeneous degree-three and degree-four parts by
\(F_3,F_4\).

Reversing each associative word and adding a sign in odd
degree gives the inverse template product. Since its first
nonconstant part has degree at least three, reversal preserves
\(F_3\). Under the fourth deletion the linear term of
\(\log((\exp X\exp Y)^{-1})\) is \(-X-Y\). The coefficients of
\(XYX\) and \(YXY\) in the cubic image are minus twice two of
the three reversal pairs. The coefficient of \(XXY\) then
forces the last pair to vanish. Thus \(F_3=0\) is necessary.
Under this condition the degree-four part of the fourth
deletion is obtained by the linear substitution alone.
The degree-four Laurent matrix coefficient is \(F_4(L_0,L_1,L_2)\),
using the derivatives at one of the normalized matrices.

The replay forms the sparse polynomials on each of the
first-three-deletion lattices. It cancels factors which are
required original exponents and substitutes exact linear
constraints. If these operations leave nonlinear equations,
scale one required exponent to one using homogeneity. Adjoin
\(h\prod_i n_i-1\) to encode that every original exponent is
nonzero. The rational Gröbner basis \(\{1\}\) then excludes the
whole lattice.

At degree five the terms come from \(F_5\) evaluated on the
linear substitution and from \(F_4\) with one letter replaced
by its quadratic term. The new terms are \([Y,X]/2\) for the
fourth deletion and \(M_i-L_i^2/2\) for the matrix substitution,
where \(M_i\) is the quadratic Laurent coefficient of \(U_i\).
If the actual exponents are \(r\) times the normalized
exponents, with first exponent \(r\), divide the quintic
coefficient by \(r^4\). This leaves \(r F_5+G_4\), with
\(G_4\) the contribution from the altered quartic substitution.
The quintic test keeps \(r\) as a variable and saturates by
\(r\) in addition to the normalized required exponents.

If fifth order leaves a lattice, the replay multiplies
exact series to sixth order. For the fourth deletion it
sends \(x,y\) to \(1+X,1+Y\) and sends \(z\) to
\((1+Y)^{-1}(1+X)^{-1}\) in the truncated noncommutative
series ring. Each integer power is expanded with generalized
binomial coefficients. For the Laurent matrices it uses
\[
 T_i^n=I+(t^{-3n}-1)C_i/(1+t+t^2)
\]
in the axes frame. The exponent balance makes the products
of \(T_i^n\) equal to the products of the determinant-one
normalizations used above. Substituting the actual signed
exponents keeps the first exponent scale throughout the
series multiplication. Reducing coefficients modulo the
known ideal during each multiplication preserves the
necessary equations. The replay first adds the sixth
deletion equations and then the sixth Laurent equations.

| Syllables | Patterns | Cubic exclusions | Quartic linear exclusions | Quartic unit ideals | Quintic unit ideals | Sixth deletion | Sixth Laurent |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 396 | 8 | 3 | 4 | 0 | 0 | 0 |
| 17 | 677 | 12 | 1 | 3 | 0 | 0 | 0 |
| 18 | 1,336 | 39 | 7 | 20 | 2 | 0 | 0 |
| 19 | 2,376 | 92 | 2 | 23 | 2 | 0 | 0 |
| 20 | 4,624 | 231 | 13 | 121 | 7 | 0 | 0 |
| 21 | 8,486 | 504 | 15 | 187 | 6 | 0 | 0 |
| 22 | 16,409 | 1,258 | 49 | 788 | 40 | 2 | 7 |

The rows exhaust the 15, 16, 68, 119, 372, 712, and 2,144
exponent lattices remaining after the first three deletions. The two quintic
exclusions at eighteen have color pattern `010101202010101202`.
The two at nineteen have pattern `0101010202010101202`.
The replay uses exact
rational polynomial arithmetic and checks the coefficient formulas
against direct Laurent products and free deletion words. The
quintic fixtures also check a signed normalization of magnitude two.
The sixth-order fixtures compare the Laurent Taylor coefficient
with an exact product and evaluate both a trivial deletion
and a nontrivial negative power in the Magnus expansion.

~~~sh
# Requires SymPy for the rational polynomial computations.
python3 -B notes/capped-boundary-deletion-jets.py 16 22
~~~

## Checks

The Lean reduction passes the independent kernel checker and
both audited theorems use only the permitted axioms. The Python
replay matches 2,401 direct first-three-deletion computations,
including a positive triple commutator, and 97 direct
fourth-deletion matrix computations. Through fifteen syllables
the pattern counts are 4, 8, 16, 36, 57, 119, and 198. The replay
matches the six remaining lattices to the rank and cubic arguments
above. The rank exclusions are paper proofs.

~~~sh
lake build +Proofs.CappedBoundaryDeletions
ulimit -s unlimited
lake env leanchecker Proofs.CappedBoundaryDeletions
python3 -B notes/capped-boundary-deletions.py 9 15
~~~
