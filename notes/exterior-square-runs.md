# Arbitrarily long negative square runs in the exterior square

Use the weighted exterior frame and conventions of the
[positive padding argument](exterior-padded-turns.md).
Write \(Q=H^2T\) and \(M=H^2T^{-1}\). The padded factor list
can also include
\[
\begin{array}{lll}
M^nQ^r & n\ge1,\ n\not\equiv2\pmod3, & r\ge n,\\
QM^nQ^r & n\ge1, & r\ge n,\\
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
has exterior scale \(2n\), so \(n\) right-hand \(Q\)'s
pay for the loss, and a left-hand \(Q\) is also safe.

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
the allowed state. Its unscaled exterior cost before the
right padding is \(2n+1\), so \(n\) right \(Q\)'s suffice.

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

## Strict drop and verification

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

This is a paper proof. The short replay checks the scaled matrix,
the two-by-two linear identities, and representative exact
cancellations in all three residues.

~~~sh
python3 -B notes/exterior-square-runs.py
~~~
