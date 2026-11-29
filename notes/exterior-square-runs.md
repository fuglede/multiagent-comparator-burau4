# Arbitrarily long negative square runs in the exterior square

Use the weighted exterior frame and conventions of the
[positive padding argument](exterior-padded-turns.md).
Write \(Q=H^2T\) and \(M=H^2T^{-1}\). The padded factor list
can also include
\[
\begin{array}{lll}
Q^sM^nQ^r & n\ge1,\ n\not\equiv2\pmod3, & r\ge1,\ s+r\ge n,\\
Q^sM^nQ^r & n\equiv2\pmod3, & r,s\ge1,\ s+r\ge n+1,\\
H^hM^nQ^r & n\equiv2\pmod3,\ h\ge1, & r\ge n+1.
\end{array}
\]
Extra left \(H\) powers on these factors are allowed as before.
Every nonempty product from the enlarged list has nonidentity
Laurent matrix. The bounds are independent of the length of
the negative run.

## Eliminate the moving first column

In a normalized input, \(X,Y\) are polynomial with a nonzero
constant pair, and \(Z\) may have a simple pole. Write \(W=tZ\)
so that all three entries are polynomial. The matrix of
\(t^2\bigwedge^2M\) in coordinates \((X,Y,W)\) is
\[
B=
\begin{pmatrix}
1-t&-t^4+t^5&-t^4+t^5-t^6\\
1&t^3-t^4&t^3-t^4+t^5\\
0&-t^3&t^4
\end{pmatrix}.
\]
For \(n\ge0\) let \(q_n\) be the lower two entries of the first
column of \(B^n\) divided by its first entry. That entry is a
unit in \(\mathbb Z[[t]]\), since the first column reduces to
\((1,1,0)^{\mathsf T}\) at zero for every \(n\ge1\).
In particular \(q_0=(0,0)^{\mathsf T}\).
For \(n\ge1\) the first entry of \(q_n\) is one modulo \(t\)
and the second is divisible by \(t^3\), by the last row of \(B\).

If the column after \(n\) applications is \((X_n,Y_n,W_n)\),
let \(R_n=(Y_n,W_n)^{\mathsf T}-q_nX_n\). By construction,
\(B(1,q_n)^{\mathsf T}\) is a scalar multiple of
\((1,q_{n+1})^{\mathsf T}\). Write \(B_{22}\) for the
lower-right two-by-two block and \(B_{12}\) for the upper-right
row. Subtracting the moving pivot yields the exact relation
\[
R_{n+1}=(B_{22}-q_{n+1}B_{12})R_n.
\]
In every step the matrix in parentheses, divided by \(t^3\),
is the same through its linear coefficient. From the rows of \(B\)
and the constant pair of \(q_{n+1}\), it is
\[
A+tD+O(t^2),\qquad
A=\begin{pmatrix}1&1\\-1&0\end{pmatrix},\qquad
D=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
\]
Thus through degree one, \(t^{-3n}R_n=(A+tD)^n(Y,W)^{\mathsf T}\).
This uses only a unit pivot, so the coefficient computation stays
over the integers.

## The three residues of the run length

Any nonempty right-hand \(Q\) run makes \(Z\) polynomial.
When the new first constant vanishes, put \(c=Y(0)\ne0\).
The last step of that run gives \(Z(0)=c\) by the third
row of \(P=t\bigwedge^2Q\). Thus \(R_0\)
has constant \((c,0)^{\mathsf T}\) and its second entry
has linear coefficient \(c\).
If the first input constant is nonzero, \(B^n\) retains a
nonzero first constant and needs no common division.

Since \(A^3=-I\), for \(n\not\equiv2\pmod3\) the first
entry of \(R_n\) has valuation exactly \(3n\).
The first pair can therefore lose at most \(3n\).
Also \(W_n=q_{n,2}X_n+(R_n)_2\), whose valuation is at
least the first-pair loss. Pair normalization allows at most
a simple pole in \(Z_n=W_n/t\). The unscaled \(M^n\) block
has exterior scale \(2n\). Each \(Q\) on either side pays
one unit of possible extra loss, and at least one on the
right ensures the input third coordinate is polynomial.

For \(n=3m+2\), the constants of \(t^{-3n}R_n\) are
\((-1)^m(0,-c)^{\mathsf T}\). The first linear coefficient
is \((-1)^m(m+1)c\). Indeed, with
\[
C=A^2D+ADA+DA^2=\begin{pmatrix}-1&1\\-1&-2\end{pmatrix},
\]
the matrix for this residue modulo \(t^2\) is
\((-1)^m(A^2+t(AD+DA-mCA^2))\).
If \(X_n\) has valuation at most \(3n\), the pair again
loses at most \(3n\) and leaves at most a simple pole.
Otherwise divide all three coordinates by \(t^{3n}\) for
the following calculation. The first pair then vanishes at
zero. Its difference \(Y_n-X_n\) has linear coefficient
\((-1)^m(m+1)c\) because \(q_{n,1}=1+O(t)\).
The constant of \(W_n\) is \(-(-1)^m c\).

For a left \(P\) step, its second coordinate in this case
has linear coefficient \([t](Y_n-X_n)-[t^0]W_n\),
which is \((-1)^m(m+2)c\ne0\).
Its third coordinate in the \(Z\) frame is \(-X_n\).
Thus the composite has loss at most \(3n+1\) and restores
the allowed state. The exterior scale including the padding
must be at least \(3n+1\), so there must be \(n+1\) total
\(Q\)'s with at least one on either side.

Alternatively, the left normalized \(H\) step gives a pair
with a nonzero linear term if \([t]X_n\ne0\).
If \([t]X_n=0\), then \([t]Y_n=(-1)^m(m+1)c\ne0\).
The first pair of \(F=t\bigwedge^2H\) has a nonzero
quadratic term because its first row contains \(-tY_n\)
and its second row lacks that term. The \(W\) coordinate
is \(-t^2W_n\), so it has valuation at least two.
The combined loss is at most \(3n+2\) with at most a
simple pole after normalization. The extra right \(Q\)
funds this case. Further left \(H\)'s use their usual bound.

## Strict drop

For the seed \((1,0,0)\), after \(Q^r\) the first
coordinate has valuation at most one at pair scale. This is
the first-jet calculation of \(P^{3j+s}\) for the seed.
The pivot entry of \(B^n\) retains that leading coefficient
because its other columns start in degree at least three.
The negative block therefore drops pair valuation by at least
\(2n-1\) from that input, and each left \(Q\) or \(H\) is
safe. The first factor acting on the seed strictly drops the
valuation. Subsequent factors preserve the allowed state with
nonnegative drop, so the exterior action cannot be identity.

## Positive padding with intervening powers of \(H\)

Let \(U\) be any word in \(H,Q\) with \(r\ge1\) occurrences
of \(Q\). Each of those contributes drop one. The \(H\)'s
contribute nonnegative drops. The final normalized column
of \(U\) has polynomial third coordinate. If its first
constant is zero and its second constant is \(c\), the
third constant \(d\) is \(c\) if the last operation in
action order was \(Q\), and zero if it was \(H\). In the
second case, a \(Q\) has already made the third coordinate
polynomial. The final \(H\) multiplies this coordinate
by \(-t^2\) before division by at most one power of \(t\).

The same moving-pivot argument applies with \([t]W=d\).
In the exceptional residue the first residual linear
coefficient becomes \((-1)^m(d+mc)\). The left \(Q\)
then has the nonzero coefficient \((-1)^m(d+(m+1)c)\).
Consequently \(Q^sM^nU\) preserves the normalized state
and has nonnegative drop if \(s+r\ge n\) in the two
regular residues, or if \(s\ge1\) and \(s+r\ge n+1\)
in the exceptional residue. With strict inequality in
the padding count the factor strictly drops valuation
on every normalized input. Products can mix these
factors with the earlier list. If one factor is from the
earlier list or has strict padding, a cyclic rotation
can place it first in action order to start the strict
drop from the seed.

## A common limit for closed projective domains

The small powers impose a separate constraint on a projective
ping-pong approach. Specialize in a valued field with
\(0<|t|<1\). Fix positive powers \(p,q\), put \(n_0=n_2=p\)
and \(n_1=n_3=q\), and set \(A_i=T^iH^{n_i}T^{-i}\) and
\(v_i=T^ie_1\), using indices modulo four. Then
\(A_{i+2}=A_i^{-1}\), and \([v_i]\) is the attracting line
of \(A_i\).

Suppose closed subsets \(U_i\) of projective space contain the
respective \([v_i]\) and satisfy \(A_i U_j\subset U_i\) for
\(j\ne i+2\). If \(n_i=1\), the identity
\(HT^{-1}e_1=(1,1,1)^{\mathsf T}=-Te_1\) yields
\(A_i[v_{i-1}]=[v_{i+1}]\), a point of both \(U_i\) and
\(U_{i+1}\).

If one power is two, choose \(i\) with \(n_{i-1}=2\).
The two allowed transitions from \([v_{i-2}]\) give
\[
A_i A_{i-1}[v_{i-2}]
  =[T^iH^{n_i}T^{-1}M e_1]\in U_i.
\]
The linear form \(\ell=(1+t)x-ty\) transforms by \(-t^{-1}\)
under \(H\). Since \(Me_1=(1-t^{-1},1,1-t)^{\mathsf T}\), applying
\(T^{-1}\) to this gives \((t-1,t-t^{-1},t)^{\mathsf T}\).
Its value under \(\ell\) is zero and its second coordinate
is nonzero. Both properties survive \(H^{n_i}\).

The plane \(\ell=0\) has eigenvectors \(e_3\) and
\(m=(t,1+t,1)^{\mathsf T}\) for \(H\), with eigenvalues
\(-t\) and one. Iterating \(A_i\) thus gives points of
\(U_i\) converging to \([T^im]\). The same reasoning gives
\([T^{i+2}m]\in U_{i+2}\). Since \(T^2m=-m\), these
two closed domains intersect. The argument applies to
archimedean and nonarchimedean specializations for any other
power \(n_i\).

Keeping the attracting planes distinguishes the two limits just
constructed. The attracting plane in frame zero is
\(\Pi=\langle e_1,m\rangle\). The transformed \(e_1\) in
\(H^{n_i}T^{-1}M\Pi\) lies in \(\ell=0\) with nonzero
middle eigenline component, and
\(\ell(T^{-1}Mm)=t^{-1}-t^3\ne0\).
The plane therefore has nonzero \(e_1\wedge m\) coefficient.
Under iteration of \(H^{n_i}\) it converges to \(\Pi\).
The limit flags in frames \(i\) and \(i+2\) have common
line \([T^im]\) and distinct planes \(T^i\Pi\) and
\(T^{i+2}\Pi\). At a unit step the two flags with the same
line also have distinct planes. In the target frame, the
plane test \((1+t)z-y\) on \(T^{-1}HT^{-1}m\) is
\(t^3-t^{-1}\ne0\).

## Exact replay

The passage from the weighted exterior matrices to the valuation
bound is a paper proof. The short replay checks the scaled matrix,
the two-by-two linear identities, and representative exact
cancellations in all three residues. It also checks the Laurent
identities giving the common projective limit. Lean verifies the moving-pivot
row identity and the exceptional residue formula for every run
length, including the nonzero coefficient after compensation.
[Lean coefficient proof](../Proofs/ExteriorSquareRuns.lean)

~~~sh
python3 -B notes/exterior-square-runs.py
lake build +Proofs.ExteriorSquareRuns
lake env leanchecker Proofs.ExteriorSquareRuns
~~~
