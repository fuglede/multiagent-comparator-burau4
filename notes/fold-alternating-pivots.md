# Alternating complementary pivots

Consider a reduced stable path of odd length with signs alternating
from \(+\) to \(+\), whose successive interior labels are nonzero
complementary powers \(a^{m_1},c^{m_2},a^{m_3},c^{m_4},\ldots\).
Here \(c=b^{-1}ab\), so each label avoids the associated subgroup
at its reversal. Inversion of all stable signs gives the other
orientation by the integral frame involution.
[Signed-height and path criteria](fold-third-pairing-path.md)

There are an even number \(N\ge2\) of pivots. Put
\(\lambda=-t\), \(s=t+t^{-1}\), \(p=s-1\), \(q=1-t\), and
\(\ell=s(1-t^{-1})\). With zero-based coordinate indices, group
the word as
\[
(b a^{m_1}b^{-1})c^{m_2}(b a^{m_3}b^{-1})c^{m_4}\cdots b.
\]
The rightmost \(b\) sends \(e_0\) to \(e_1\). After removing it
the pairing is entry \((0,1)\) of an alternating matrix product.
For odd \(j\) put \(i_j=0\), \(u_j=-m_j\), and for even \(j\)
put \(i_j=1\), \(u_j=m_j\). Factor \(j\) multiplies the
outer coordinate \(1-i_j\) by \(\lambda^{u_j}\). On the active
coordinates \(i_j,2\) it is
\[
E\operatorname{diag}(\lambda^{-u_j},1)E,\qquad
E=\begin{pmatrix}p&\ell\\q&-p\end{pmatrix}.
\]
Indeed \(b\) acts by the swap times \(E\) in coordinates \(1,2\).
Conjugating the diagonal matrix of \(a\) gives the claimed
two active blocks. Write \(g_j=\lambda^{-u_j}-1\). The active
block is exactly
\[
T_j=\begin{pmatrix}
  1+p^2g_j & p\ell g_j\\
  pqg_j & 1+\ell qg_j
\end{pmatrix}
\]
because \(E^2=1\).

## Exact expansion and leading degree

Expand each factor as the sum of its active block and its outer
diagonal entry. Both endpoints have to be active and no two
outer factors can be adjacent because their supported axes are
different. Choose any independent subset \(J\) of the interior
positions \(2,\ldots,N-1\) for the outer factors. The product
has a unique intermediate coordinate across every boundary.
Between two active blocks the shared coordinate is \(2\).
At an outer block it is the active axis of either neighbor.
The resulting scalar term is
\(\prod_{j\in J}\lambda^{u_j}\) times one entry of \(T_j\)
for every \(j\notin J\). The row uses the active axis if
\(j=1\) or \(j-1\in J\), and the column uses the active axis
if \(j=N\) or \(j+1\in J\). Other entries use coordinate \(2\).
Summing over \(J\) gives the exact pairing.

All four entries of \(T_j\) have degree
\(2+\max(-u_j,0)\) at infinity because \(u_j\ne0\).
Thus a highest-degree subset can use outer indices only where
\(u_j\ge2\). Such an index changes the degree by \(u_j-2\).
Let \(M\) be the maximum weight of an independent subset of
these eligible positions with those weights. An upper bound on
degree is \(D=2N+\sum_j\max(-u_j,0)+M\).

The leading coefficients of \(p,\ell,q\) are respectively
\(1,1,-1\). The sign on the leading coefficient of an active
entry is the sign of the leading coefficient of \(g_j\),
with an extra minus on row \(2\). The number of those rows
is \(N-1-2|J|\), of fixed parity. For \(u_j\ge2\), the
leading sign of \(g_j\) is minus and the sign of its outer
phase is \((-1)^{u_j}\). Relative to the all-active term,
a subset of weight \(M\) therefore contributes sign
\((-1)^{M+|J|}\). Up to the all-active sign the coefficient
at degree \(D\) is exactly
\[
(-1)^M\sum_{J\text{ of weight }M}(-1)^{|J|}.
\]
It can be calculated by scanning the path with two states
that record whether the preceding position was in \(J\).
Keep the maximum weight in each state and add the signed
counts in ties.

Laurent inversion conjugated by \(\operatorname{diag}(1,1,-t)\)
fixes the stable matrix and sends \(a\) to \(a^{-1}\).
The two axial coordinates are unchanged by this conjugation.
The same formula with every \(u_j\) negated gives the lower
extreme. A nonzero coefficient at either bound excludes
the path. In particular, if the positive eligible exponents
are all odd, their weights are all odd, so \(|J|\equiv M\)
for all maximizing sets. Their signs agree and the upper
coefficient is nonzero. Applying inversion, a zero requires
both a positive even and a negative even interior \(u_j\).
This excludes the all-odd family for arbitrary lengths and
arbitrary magnitudes.

## An isolated large interior exponent

In fact a zero needs at least two interior entries \(u_j\ge2\)
and at least two interior entries \(u_j\le-2\). If there is
no interior entry at least two, the empty subset gives the
sole maximum at the upper bound. If there is exactly one
such entry and it exceeds two, selecting it gives the sole
maximum. The remaining upper-end case is one interior
entry equal to two, at position \(j\).

Set \(z=\lambda^{-1}\), \(P=(1+z+z^{-1})^2\), and
\(g_u=z^u-1\). Conjugating by \(\operatorname{diag}(1,1,\ell/p)\)
and swapping the two arms at each step converts the even
alternating product into the product of the moving matrices
\[
M(u)=
\begin{pmatrix}
0 & 1+Pg_u & Pg_u\\
z^{-u} & 0 & 0\\
0 & (1-P)g_u & 1+(1-P)g_u
\end{pmatrix}.
\]
The endpoint is still entry \((0,1)\). The swap \(S\)
exchanges the first two coordinates. The unswapped active
factors are powers of the one for \(u=1\), so
\(M(2)=M(1)S M(1)\).

The left and right eigenvectors of \(M(1)\) with
eigenvalue \(z^{-2}\), normalized at coordinate two, are
\[
\ell_*=\left(
\frac{z(1+z)}{1+z+z^2},\
\frac{1+z}{1+z+z^2},\
1\right),
\qquad
r_*=\left(
-\frac{1+z+z^2}{(1+z)(1+z^2)},\
-\frac{z(1+z+z^2)}{(1+z)(1+z^2)},\
1\right)^{\mathsf T}.
\]
Direct multiplication gives both eigenvector identities
and \(\ell_* S r_*=0\). Hence \(\ell_*M(2)r_*=0\)
identically.

Scale each moving factor by \((-Pg_u)^{-1}\) and denote it
by \(\widehat M(u)\). With \(v=(-1,0,1)^{\mathsf T}\),
\(w=(0,1,1)\), and \(Q=vw\), the initial terms are
\[
\widehat M(1)=Q+zE_{10}+O(z^2),\qquad
\widehat M(u)=Q+O(z^2)\ (u<0),\qquad
\widehat M(2)=Q+E_{10}+O(z).
\]
Here \(E_{10}\) has a single one in row one and column
zero. Even for unrestricted endpoint exponents, the first
row of the first factor and the second column of the last
factor have these same constant boundary directions and
no linear correction. Their third entries are units.

Normalize the row and column multiplying the exceptional
factor by their third coordinates. Let \(r_L,r_R\) count
the consecutive interior entries equal to one immediately
to the left and right of \(j\). Each run starts at a
boundary where the normalized row is \(w+O(z^2)\) or
the column is \(v+O(z^2)\). For an interior boundary
this follows from the constant rank-one term \(Q\) and the
absence of a linear term when \(u<0\). At either endpoint
it follows from the stated boundary row or column.

The eigenvectors begin with
\(\ell_*=w+ze_0^{\mathsf T}+O(z^2)\) and
\(r_*=v-ze_1+O(z^2)\). Each projective multiplication
by \(\widehat M(1)\) contracts differences by at least
one power of \(z\). For a row difference \(\delta\),
the normalized numerator is
\(\delta\widehat M(1)-(\delta\widehat M(1))_2\ell_*\).
The constant \(Q\) contribution cancels. If the leading
difference is \(\beta z^d e_0^{\mathsf T}\), the first
remaining term is \(\beta z^{d+1}e_0^{\mathsf T}\),
since \(e_0^{\mathsf T}v=-1\) and
\(e_0^{\mathsf T}E_{10}=0\). The denominator has constant
one. For column differences the same calculation uses
\(we_1=1\) and \(E_{10}e_1=0\), sending a leading
\(\beta z^d e_1\) to \(\beta z^{d+1}e_1\).
Consequently the incoming row and outgoing column have
first differences \(-z^{r_L+1}e_0^{\mathsf T}\) and
\(+z^{r_R+1}e_1\), respectively.

The central overlap of the two eigenvectors vanishes.
Inserting either first difference into \(\widehat M(2)\)
gives coefficient \(+1\) at its respective order, since
\(e_0^{\mathsf T}(Q+E_{10})v=-1\) and
\(w(Q+E_{10})e_1=1\). The term involving both differences
has higher order. Thus the first nonzero coefficient has
order \(1+\min(r_L,r_R)\) with coefficient one, or two
when the distances coincide. Restoring the scalar factors
gives the exact highest Laurent degree
\[
\sum_i\bigl(2+\max(-u_i,0)\bigr)-1-\min(r_L,r_R).
\]
The absolute value of the leading coefficient is the
number of nearest boundaries. Inversion gives the
lower-end assertion.

The replay verifies both eigenvector identities after
clearing denominators and checks the predicted degree
and coefficient against 380 original Artin paths.

```sh
python3 -B notes/fold-alternating-isolated-power.py
```

## Up to eight outside pivots

The next coefficients exclude all alternating outside paths
with at most eight pivots, with unrestricted signed exponents.
The calculation also gives necessary conditions at arbitrary
length when there are two interior entries \(u_j\ge2\).

Use the active block \(I+g_u\left(\begin{smallmatrix}
P&P\\1-P&1-P\end{smallmatrix}\right)\) in the frame above.
Write its entries as \(r_j,a_j,b_j,s_j\) in row order.
Divide the pairing by the all-active term, and let
\(\eta_j\) be the ratio for selecting only the inactive
position \(j\). For an independent set of inactive
positions, multiply their \(\eta_j\). The only corrections
occur when an active position has both neighbors inactive.
At that position the exact correction factor is
\[
\frac{r_j s_j}{a_j b_j}
=1+\frac{z^{u_j}}{a_j b_j}.
\]
This follows from the determinant \(z^{u_j}\) of the
active block. Each correction begins in order at least
five in \(z\), since \(P\) and \(1-P\) have poles of
order two and \(u_j\ne0\). After shifting by the maximal
weight \(M\), such corrections cannot affect coefficients
through order four. An inactive position with \(u_j<0\)
contributes order at least four. The other factors are
\[
\eta_j=-z^{2-u_j}(1-2z+O(z^2))\quad (u_j\ge2),
\qquad
\eta_j=-z+O(z^2)\quad(u_j=1).
\]
The neighboring entry ratios differ from their leading
signs only from order two onward.

Suppose exactly two interior entries are at least two.
If they are adjacent, or if both exceed two, the signed
leading count is nonzero. For adjacent entries both
equal to two, the count is \(1-2=-1\).
If the entries are nonadjacent and exactly one exceeds
two, the maximizing sets choose the larger entry and
optionally the entry equal to two. Their first correction
has coefficient \(-2\). An interior unit entry contributes
\(+1\) at that order precisely when it is adjacent to the
entry equal to two and can be selected with the larger
entry. Dropping the larger entry when its weight is one
has zero net contribution because the entry equal to two
then remains optional. A zero therefore requires two
eligible unit neighbors in this case.

If both entries equal two and are nonadjacent, a unit
entry adjacent to both gives a nonzero coefficient at
order one. In the absence of such an entry, let \(n_1,n_2\)
count the interior unit neighbors of each entry equal to
two. The two neighbor sets are disjoint. Let \(b\) count
pairs, one from each set, whose positions are adjacent.
The coefficient at order two is
\[
4-2(n_1+n_2)+n_1n_2-b=(2-n_1)(2-n_2)-b.
\]
The four comes from choosing among the two entries equal
to two. Selecting one unit neighbor blocks one of them
and contributes minus two. Selecting two compatible unit
neighbors of different entries contributes one. A choice
that leaves both entries optional contributes at higher
order. For two eligible exponents, at most one interior
unit entry therefore forces the pairing to be nonzero.

There is also an exclusion when at most four interior
entries are at least two and no interior entry is one.
To third order, the sum over inactive choices factors by
the consecutive components of the eligible positions.
An isolated position loses at most one degree, and a
consecutive pair has nonzero leading coefficient. For a
consecutive triple, a vanishing leading coefficient
requires exactly two maximizing sets, a singleton and
the pair of endpoints. This occurs when the positive
endpoint weights sum to the middle weight, or when a zero
endpoint weight can be added to a strictly dominating
other endpoint. At weight \(M-1\) the signed count is
nonpositive in both situations. The first correction
from the two maximizing sets contributes minus two.

A consecutive block of four zero weights has leading
count \(1-4+3=0\) and first correction minus four.
For maximum weight \(M>0\), a leading cancellation
equates the numbers of maximizing singletons and pairs.
If at least two pairs maximize, their first correction
has magnitude at least four with negative sign. There
are too few positive contributions at weight \(M-1\)
to cancel it. If one pair and one singleton maximize,
the maximizing singleton must be at one of the two
inner positions, since an endpoint with maximal single
weight belongs to two pairs. Its sole compatible endpoint
has weight zero. When \(M>1\), both other pairs can have
weight \(M-1\) only if the remaining endpoint itself has
that weight and contributes a negative singleton. When
\(M=1\), the other three weights are zero and the signed
count at weight zero is \(1-3+2=0\). Hence the first
correction cannot vanish in either case.

The only factored case reaching order four is four
isolated entries equal to two. Their coefficient is
\(2^4\). A negative entry could have order four only
if it equals minus one. Selecting it leaves at least
two of the four entries optional, since it blocks only
its two neighbors, so its order-four contribution
cancels. The active-entry correction factors still have
order at least five. This closes the no-unit case.

For at most eight pivots there are at most six interior
positions. The isolated-exponent result requires at
least two entries of each eligible sign. If both signs
have exactly two, at least one sign has at most one
matching unit entry. If one sign has two and the other
has more, there is at most one unit entry in total.
The remaining case has three of each sign and no unit
entries. These are all excluded by the preceding
conditions, with Laurent inversion for the negative sign.

The replay also checks 5,760 two-by-two profiles,
1,280 three-by-three profiles, and 600 longer cases
with no positive unit pivot by original Artin multiplication.

## Three eligible exponents and one unit exponent

Three interior entries at least two and at most one
interior entry equal to one also give a nonzero pairing.
Through the third correction, use the partition sum
in the \(\eta_j\) above. Choosing the unit position
removes its neighbors from the eligible support, and
adds one to the order from its own \(\eta_j\).

If the three eligible positions are independent, let
\(r\) be the number of zero weights among them. The
coefficient of the first contribution has magnitude
\(2^r\) at relative order \(r\). Choosing the unit
position removes at most two eligible positions.
If it removes \(n\) zero weights and positive
weights summing to \(m\), its contribution has
order \(1+m+r-n\) and magnitude \(2^{r-n}\).
An equal order requires \(n=1,m=0\) or \(n=2,m=1\).
The first has unequal coefficient magnitudes. The
second would remove three eligible positions and
is impossible.

If the eligible support is a consecutive pair and
an isolated entry, a vanishing top requires the
isolated weight to be zero. The first correction
from the eligible support is then twice the nonzero
leading count of the pair. A unit choice can
contribute at that order only by removing the
isolated entry while preserving a maximizing pair
choice. It removes at most one member of the pair,
and restricting an adjacent pair this way cannot
increase the magnitude of its most significant
signed count at the original weight. Thus it cannot
cancel twice that count.

For three consecutive eligible positions, a vanishing
top has first correction at most minus two by the
preceding calculation. A unit position can remove
only an endpoint. At the original maximum weight,
the remaining pair then has at most one maximizing
choice, under either of the two leading cancellation
patterns for the triple. The unit contributes at
most one to the first correction. This excludes
the final arrangement.

## Runs of eligible exponents at arbitrary length

Partition the interior positions with \(u_j\ge2\) into maximal
consecutive runs \(C\). For each run let \(M_C\) be its maximal
independent weight and put
\[
Z_C=z^{M_C}\sum_{J\subseteq C\text{ independent}}\prod_{j\in J}\eta_j.
\]
Let \(\nu_C\) be the order of \(Z_C\) at \(z=0\), assuming it is
finite. For any position \(i\), let \(L_i\) be the sum of these
orders for the distinct runs containing \(i-1\) or \(i+1\).

The all-active term times the product of the run sums gives the
first nonzero Laurent coefficient if both of the following hold.

- For every interior position \(j\) with \(u_j<2\), require
  \(L_j<2-u_j+\max(-u_j,0)\).
- For every position \(i\) with both neighbors in the interior,
  require \(L_i<4+\lvert u_i\rvert\).

To prove this, expand the exact correction factors over their
selected centers \(D\), and group inactive choices by their
selected ineligible positions \(I\). Fix \(I,D\). Each selected
ineligible position forbids its neighbors. A selected center
requires both neighbors to be inactive, which also forces the
center to be active. After removing incompatible choices, the
remaining eligible choices factor by their runs. A run with no
neighbor of \(I\) or \(D\) retains its full sum \(Z_C\). Every
constrained run has order at least zero after multiplication by
\(z^{M_C}\), since its independent choices all have weight at
most \(M_C\).

The exact orders of a selected ineligible factor and a selected
correction are \(2-u_j+\max(-u_j,0)\) and \(4+\lvert u_i\rvert\),
respectively. Their sum exceeds the total loss from all
constrained runs whenever \(I\cup D\) is nonempty, by the two
inequalities. The term for empty \(I,D\) contributes the product
of the \(Z_C\) at order \(\sum_C\nu_C\). Thus the highest Laurent
degree is
\[
2N+\sum_j\max(-u_j,0)+\sum_C(M_C-\nu_C),
\]
and its leading coefficient has absolute value the product of
the absolute leading coefficients of the \(Z_C\).

In particular, with no positive interior units, the hypotheses
hold if each run has order at most one. The component argument
above gives this for all runs of size at most four. It also
holds for an arbitrary-length run of a single exponent. For
a constant exponent larger than two, the size of every
maximizing subset is the same, so their signs agree.
For a run of twos let
\(I_n(x)=\sum_{J\subseteq\{1,\ldots,n\}\text{ independent}}x^{|J|}\).
Modulo \(z^2\) its normalized sum equals \(I_n(-1+2z)\).
The recurrence \(I_n=I_{n-1}+xI_{n-2}\), starting with
\(1,1+x\), gives \(I_n(-1)=0\) exactly when \(n=3k+1\).
The differentiated recurrence gives
\(I_{3k+1}'(-1)=(-1)^k(k+1)\), so every such zero has order
one. This excludes the family even when the number and
lengths of the constant runs are unbounded. Inversion gives
the corresponding negative-side criterion.

The replay computes the first two normalized coefficients in
each run by recurrence, predicts the Laurent degree and the
coefficient magnitude, and checks them against original Artin
multiplication. The cases include adjacent runs separated by
only one negative exponent and unit exponents adjacent only
to runs of order zero.

```sh
python3 -B notes/fold-alternating-component-terms.py
```

## Quadratic coefficient and simultaneous cancellation

Use \(t=-e^x\) and conjugate the matrices to the basis whose
third vector is scaled by \(e^{x/2}\). In this basis the
stable matrix is even in \(x\), and the diagonal generator
is \(\exp(xD_0)\) where \(D_0=\operatorname{diag}(-1,1,0)\).
Write \(N_h=B(0)^hD_0B(0)^{-h}\). The expansion of a pivot
with height \(h=1\) or \(-1\) and exponent \(m\) begins with
\(I+xmN_h+x^2m^2N_h^2/2\). The \((0,1)\) entries of \(N_h\)
and \(N_h^2\) vanish. Of the four ordered two-pivot products,
only \(N_1N_{-1}\) has a nonzero \((0,1)\) entry, equal to
72 by integer multiplication. Hence the quadratic
coefficient of the pairing is
\[
-72\sum_{j<k:\,j\text{ odd},\,k\text{ even}} u_j u_k.
\]
Its value is also the quadratic coefficient in \(t+1\)
since the lower coefficients vanish.

The signed list \((1,2,-2,2,1,1)\) gives zero at both leading
bounds and in the quadratic coefficient. The exact pairing
has exponents from \(-18\) to \(12\) and 31 nonzero coefficients.
Thus the three tests together leave some alternating paths.

These are paper arguments. The independent exact replay checks
the expansion, both leading coefficients, and the quadratic
coefficient for 496 paths, along with the simultaneous-cancellation
example.

```sh
python3 -B notes/fold-alternating-pivots.py
```
