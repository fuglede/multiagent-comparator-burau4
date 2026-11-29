# Mixed negative runs in the exterior square

Use the weighted exterior coordinates of the
[square-run calculation](exterior-square-runs.md). Write
\(J=HT^{-1}\), \(M=H^2T^{-1}\), and \(Q=H^2T\).
Let \(V\) be any nonempty product of blocks
\[
 M,\qquad JM^{3m}J,\qquad HM^{3m+2}H\quad(m\ge0).
\]
Give the three types weights one, \(3m+1\), and \(3m+3\),
respectively. Let \(N\) be the sum of these weights.
There is no bound on either the number of blocks or their
magnitudes. In particular, two neighboring negative unit
turns may enclose any multiple of three negative square
turns, while the squares outside these pairs are unrestricted.

Let \(U\) be any product of \(H,Q\) with \(r\ge1\) copies
of \(Q\). The factor \(Q^s VU\) preserves the normalized
state and has nonnegative valuation drop under either of
the following conditions.

- The first entry of the first column of \(D_0(V)\) is nonzero,
  and \(s+r\ge N\).
- That entry is zero, \(s\ge1\), and \(s+r\ge N+1\).

Here \(D_0(V)\) is the product, in written order, of the
integer matrices
\[
 A=\begin{pmatrix}1&1\\-1&0\end{pmatrix},
 \qquad U_m=\begin{pmatrix}1&0\\-m&1\end{pmatrix},
 \qquad V_m=\begin{pmatrix}m&-1\\1&0\end{pmatrix}
\]
in the order of the three block types.
The drop is strict on every normalized input when the
corresponding count inequality is strict. When \(U=Q^r\),
the factor always has strict drop from the seed, even at
equality. Such factors can be combined with the earlier
[padded blocks](exterior-padded-turns.md). One factor must
give the strict drop from the seed after cyclic rotation.
The resulting cyclic signed syllable words have nonidentity
Laurent matrices.

## The square and paired-unit residual matrices

Use \(W=tZ\), so the normalized three-coordinate input is
polynomial and the constant pair of \(X,Y\) is nonzero. For
a prefix of the scaled operators, write its moving first
column as a unit times \((1,q_Y,q_W)^{\mathsf T}\). On the
other two coordinates, subtract \((q_Y,q_W)^{\mathsf T}X\).
When a further scaled operator \(S\) changes the two ratios
to \(q'\), the residual matrix is
\(S_{22}-q'S_{12}\), using the block row and matrix formed
by the last two columns. This is the same exact
pivot elimination as for powers of one negative square.

The scaled exterior operator of \(M\) is the polynomial
matrix \(B\) in the square-run calculation. Its first
column has constant pair \((1,1)\) and third entry zero.
Its upper-right row starts in degree four. Thus after
each \(B\) step, regardless of the old polynomial ratios,
\[
 q'_Y=1+t+O(t^2),\qquad q'_W=O(t^3).
\]
Entrywise substitution in \(B_{22}-q'B_{12}\) gives
\[
 t^{-3}(B_{22}-q'B_{12})
 = E(t)+O(t^3),\qquad
 E(t)=\begin{pmatrix}1&1+t^2\\-1&t\end{pmatrix}.
\]

The scaled exterior operator of \(J\) in the same frame
is
\[
 A_J=\begin{pmatrix}
 -1&-t^3&-t^3+t^4\\
 0&t^2&t^2-t^3\\
 0&t&-t^2
 \end{pmatrix}.
\]
Its first pivot remains a unit and its new lower ratios
have orders at least two and one, respectively. The
correction from the upper-right row therefore starts in
degree four in the residual matrix. In particular
\[
 t^{-1}((A_J)_{22}-q'(A_J)_{12})
 = L(t)+O(t^3),\qquad
 L(t)=\begin{pmatrix}t&t-t^2\\1&-t\end{pmatrix}.
\]
The first lower ratio after \(A_J\) is zero modulo \(t\).

The normalized residual of \(JM^{3m}J\) initially has
the common factor \(t^{9m+2}\). Its matrix after that
factor agrees with \(L(t)E(t)^{3m}L(t)\) through degree
two. The constant term vanishes. In fact
\[
 E(t)^3=-I+tC_1+t^2 C_2+O(t^3),\qquad
 C_1=\begin{pmatrix}-1&1\\-1&-2\end{pmatrix},\quad
 C_2=\begin{pmatrix}-2&0\\0&-1\end{pmatrix}.
\]
Expanding \((-I+tC_1+t^2C_2)^m\) through degree two and
multiplying by \(L\) on both sides yields
\[
 t^{-1} L E^{3m} L =
 (-1)^m\left[
 U_m+t\begin{pmatrix}
 m&0\\ (m-3m^2)/2&2m
 \end{pmatrix}\right]+O(t^2).
\]
Thus the residual factor of a paired-unit block is
\(t^{9m+3}\) times a matrix with unimodular constant
coefficient.

## Extra weight at both ends

The scaled operator of \(H\) in the \(W\) frame is
\[
 F=\begin{pmatrix}
 -1+t&-t&t^4\\
 -1&0&-t^3\\
 0&0&-t^2
 \end{pmatrix}.
\]
Starting with \(q=(0,0)\), all three primitive operators
preserve \(q_W\in t\mathbb Z[[t]]\). For \(F\) the new
third ratio has order at least three. Its second ratio
starts as \(q'_Y=1+(1-q_Y(0))t+O(t^2)\), by dividing
the second component of \(F(1,q_Y,q_W)^{\mathsf T}\)
by its first component. Therefore its residual divided
by \(t\), through degree two, has the form
\[
 \begin{pmatrix}1+\alpha t+\beta t^2&-t^2\\0&-t\end{pmatrix},
 \qquad \alpha=1-q_Y(0)\in\{0,1\}.
\]
The value of \(\beta\) is immaterial below. Before the
left \(F\) there has just been a square step, so its
\(\alpha\) is zero.

In a block \(HM^{3m+2}H\), multiply the two displayed
matrices on either side of \(E^{3m+2}\). The constant
term vanishes since \(A^{3m+2}\) has top-left entry zero.
Dividing by \(t\) and expanding through its linear term
gives
\[
 (-1)^m\left[
 V_m+t\begin{pmatrix}
 \alpha m+(3m^2-m)/2&-2m-1\\
 \alpha+2m+1&-1
 \end{pmatrix}\right]+O(t^2).
\]
This again follows from the formula for \(E^{3m}\) and
multiplication by \(E^2\). Both quadratic coefficients
\(\beta\) disappear since they multiply the zero
top-left constant of \(E^{3m+2}\). The matrix of the
block on the residual thus contains the factor
\(t^{9m+9}\), three times its assigned weight.

For the whole core the scaled exterior cost is \(2N\).
Its residual is \(t^{3N}\) times a two-by-two matrix
with unimodular constant coefficient. Its first two
jets come from multiplying the displayed jets. The
factor \((-1)^m\) on a block only changes the global sign.

## A coefficient inequality stable under both blocks

For a residual vector beginning
\((y_0+y_1t,w_0+w_1t)^{\mathsf T}\), put
\[
 \mathcal A=2(y_0w_1-w_0y_1)+w_0^2 .
\]
This is twice the determinant of the constant and
linear coefficient vectors after the first-order shear
\(I-t\left(\begin{smallmatrix}0&1/2\\0&0\end{smallmatrix}\right)\).
It is invariant under negating the whole vector.

A square residual step increases \(\mathcal A\) by
\((y_0+w_0)^2\). A paired-unit residual step increases
it by \(m y_0^2\). The increase for the block with
extra weights at both ends is
\[
 (w_0-(m+\alpha)y_0)^2+
 (3m+1-2m\alpha-\alpha^2)y_0^2 .
\]
The last multiplier is \(3m+1\) or \(m\), according as
\(\alpha=0\) or \(\alpha=1\). All three increases are
nonnegative. The identities follow from the two-coefficient
multiplication rules, so they apply to every product
of these blocks and over the integers.

After the positive padding, if the first constant is zero,
the input residual starts at \((c,0)\) with \(c\ne0\),
and its third linear coefficient \([t]W\) is \(d=0\) or
\(d=c\). This is the earlier \(H,Q\) padding calculation.
The initial area is therefore \(2cd\ge0\).
If the first output residual constant vanishes, the
other constant is \(w=\pm c\), since the constant
matrix is unimodular. Equality of the new first linear
coefficient with \(w\) would make the final area
\(-w^2<0\), contradicting monotonicity. Thus the first
linear coefficient minus \(w\) is nonzero.

## Conversion to valuation drop

If the input first constant is nonzero, the core's unit
pivot keeps a nonzero first constant. In the other case,
a nonzero residual first constant after division by
\(t^{3N}\) bounds the first-pair loss by \(3N\). The same
bound holds if the first coordinate itself has valuation
at most \(3N\). In either case the identity
\(W=q_WX+R_W\) bounds the third coordinate at pair scale
by a simple pole in \(Z=W/t\).

For the remaining collision, divide the output of the
scaled core by \(t^{3N}\). Both \(X,Y\) now have zero
constant, and the constant of \(W\) is \(w\).
The normalized left \(Q\) has first linear coefficient
\([t]Y-w\) and second linear coefficient \([t](Y-X)-w\).
If the last core step in action order is a unit turn
then \(q_Y(0)=0\) and the former is the nonzero recovery
coefficient. A final \(B\) or \(F\) gives \(q_Y(0)=1\)
and the latter coefficient. The third coordinate of this
\(Q\) in the \(Z\) frame is \(-X\), so after division
the recovered state again has polynomial third coordinate.
The first-pair loss including this \(Q\) is at most
\(3N+1\). These bounds give the stated padding counts.

For \(U=Q^r\), the seed reaches the core with first
valuation at most one. If the first block in action
order is a square or a paired-unit block, its nonfirst
columns are divisible by \(t^3\). This holds for \(B\),
for \(A_J^2\) by its triangular blocks, and for
\(BA_J\) by the orders of the columns. Hence the unit
pivot retains the first valuation, with all other
valuations at least that value.

If the core instead starts by applying the right \(F\)
of a block with extra weights, the scaled first
valuation stays at most one unless \(r=1\). Indeed,
whenever \(r=3j+1\) the input constants are \((0,c)\)
and its first linear coefficient is \(-(j+1)c\).
The output first linear coefficient is \(jc\).
For \(r=1\), the exact identity \(X+tY=0\) is
preserved by \(F\) and its output \(Y\) has valuation
one. So its first valuation is two. The next primitive
is \(B\), which retains the first valuation in all these
cases and leaves the other valuations at least that
value. Every later primitive has a unit first pivot
and higher nonfirst entries in its first row, so it
retains this order. The full core's scaled first
valuation is at most two in this case, and its scale
is at least six. This proves strict drop from the seed
also for these blocks.

## An unpaired unit next to either end

A core may also start in action order with \(JM^p\) for
\(p\equiv1\pmod3\), or finish with \(M^nJ\) under the
conditions below. Either extension, or both, can be
used with an empty middle product. The full core must
be nonempty.

For the starting segment \(JM^p\), the residual after
extracting \(t^{3p+1}\) agrees with \(L E^p\) through degree
one. The constant residual from the positive padding is \((c,0)\)
when the first pivot coordinate vanishes at zero.
The \(E^p\) part maps this constant to
\(\pm(c,-c)\). Multiplication by \(L\) then leaves a
nonzero constant on the second coordinate and zero
first linear coefficient. The resulting area is \(c^2\).
It can therefore be used as input to the same area
argument for all the middle blocks. In the budget, add
\(p\) to \(N\) and use the second column of \(D_0(V)\)
for the first and second constants. Indeed the starting
segment adds \(2p+1\) to the scaled cost and \(3p+1\)
to the extracted residual exponent, so their
difference increases by \(p\).

For a finishing segment \(M^nJ\), let \((y,w)\) be the
constant pair of the residual immediately before this
segment, with the common powers of \(t\) removed.
The zero or nonzero condition on \(y\) is determined
by the applicable column of \(D_0(V)\).
After extracting the additional power \(t^{3n+1}\),
the segment's matrix agrees with \(E^n L\) through
degree one.

If \(y\ne0\), application of \(L\) leaves the leading
pair \((0,y)\). If \(n\equiv1,2\pmod3\), the first
entry of \(A^n(0,y)^{\mathsf T}\) is nonzero. This
allows the finishing segment with \(n\) added to the
padding count of the preceding core. In this case the
preceding core has a nonzero first residual constant.

If \(y=0\), then \(w\ne0\) and the first linear
coefficient \(y_1\) differs from \(w\) by the
nonnegative area inequality. The \(L\) step has zero
constants and gives linear pair \((w,y_1-w)\).
For \(n\equiv0\pmod3\) the new first linear coefficient
is \(\pm w\), and for \(n\equiv2\pmod3\) it is
\(\pm(y_1-w)\). Both are nonzero. Thus add \(n+1\)
to the regular budget of the preceding core when
\(n\equiv0,2\pmod3\) and its first residual constant
vanishes. No left \(Q\) is needed for this recovery.
The extra one in the padding count covers the
common linear factor. In both cases the first pair
survives at or before the full common residual
order and \(W=q_WX+R_W\) ensures the same pole bound.

In particular, a finishing \(M^{3m+2}J\) can be used
after any middle product. When both ends are present,
the padding counts add. The drop is strict if the
available count exceeds the stated bound, or from the
seed when \(U=Q^r\). The seed argument for a starting
segment uses its first \(B\) in action order to preserve
the order of \(X\). When the action starts with the
right-hand unit of a finishing segment, the initial
\(A_J\) also retains the order of \(X\), which is at most
one. Its other two output coordinates have at least
that order, since their matrix entries have positive
orders. The subsequent unit pivots preserve it.

An interior \(JMJ\) can decrease the area. Its residual
after extracting \(t^5\) starts with the constant matrix
\(\left(\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right)\)
and first linear row \((1,0)\). Starting with the seed
after positive padding \(HQ\) gives first residual
constant \(-1\), second constant zero, and area zero.
The output has first constant zero, second constant
\(-1\), and first linear coefficient \(-1\), giving
area \(-1\). This is a reachable obstruction to applying
the same monotonicity directly to every interior unit pair.

## Replay and scope

The Laurent conversion is a paper proof. Lean verifies
the three area changes, their composition in action order,
the starting area for an unpaired unit, and the nonzero
recovery conclusion. The short exact checker verifies the
scaled residual matrices, sharp first-pair recovery with
each of the three final operator types, and both cases of the
extra terminal segment.

~~~sh
python3 -B notes/exterior-mixed-square-runs.py
lake build +Proofs.ExteriorMixedSquareRuns
lake env leanchecker Proofs.ExteriorMixedSquareRuns
~~~
