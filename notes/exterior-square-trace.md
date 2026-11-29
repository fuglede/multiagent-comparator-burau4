# Square turns against arbitrary positive magnitudes

Every cyclic turning word with all negative magnitudes equal
to two and arbitrary positive magnitudes has nonidentity
Laurent matrix. When the word has a positive turn, its trace
has a pole at zero. This includes positive units without a
condition on the adjacent square counts.

Use the notation \(M=H^2T^{-1}\), \(Q=H^2T\), and \(K=HT\).
In action order, factor the word into a positive turn
\(H^{a_i}Q\), \(a_i\ge-1\), followed by \(r_i\ge0\) copies
of \(M\). The case \(a_i=-1\) is \(K\). The order of the
trace is exactly
\[
        \sum_i k_i-\sum_i(a_i+2+r_i),
\]
where \(k_i=1\) in the following two cases and zero otherwise.

| Positive turn | Following square count for \(k_i=1\) |
| --- | --- |
| \(a_i\ge0\) | \(r_i\equiv2\pmod3\) |
| \(a_i=-1\) | \(r_i\equiv1\pmod3\) |

If there is a square, the second sum exceeds the number of
positive turns. If there are no squares, the first sum is
zero. The all-negative case follows from the
[leading matrix for negative cores](exterior-leading-planes.md).
The [signed turn transfer](free-group-ping-pong.md) gives the
corresponding folding-word result. Reversing the turn
orientation gives the analogous result for positive squares
and arbitrary negative magnitudes.

## The principal scalar

Work in the \(H\) eigenbasis of the
[trace calculation](exterior-parity-trace.md). Remove the
scalar of order \(-(a+2)\) from a positive turn, including
the unit \(1+t\) used there. Its matrix becomes
\[
     S_a=D_aC=u_a\lambda+R_a,qquad
     u_a=(1,(-1)^at^{a+1},-t^{2a+3})^{\mathsf T},\qquad
     \lambda=(1,-t-t^3,-t^3).
\]
Here \(D_a=\operatorname{diag}(1,(-t)^a,t^{2a})\), with
\(D_{-1}C\) polynomial. The first row and column of \(R_a\)
are zero. For \(a\ge0\) its entries have order at least
\(a+3\), by the previous positive separator calculation.

For \(r=3m+\eta\) with \(0\le\eta<3\), write \(U_r\) for
normalized \(M^r\), using the sign that gives leading
pair matrix \(A^\eta\) with
\(A=\left(\begin{smallmatrix}1&1\\-1&0\end{smallmatrix}\right)\).
Its scale is \(t^r\). Take \(U_0=I\). Then the factor of
the normalized word is
\[
        U_r S_a=v\lambda+E_{a,r},\qquad
        v=U_r u_a,\qquad E_{a,r}=U_rR_a .
\]
The third constant of \(v\) is zero for every \(a,r\).
For \(r>0\) the third row of \(U_r(0)\) is zero in
the eigenbasis. For \(r=0\) the third component of \(u_a\)
has order at least one.

The scalar \(\lambda v\) has the orders in the table above.
For \(a\ge0\), the leading pair of the source is \(e_1\),
and the residues zero and one have first constant one.
In residue two the first linear coefficient is
\(m+1+\mathbf1_{a=0}\), as in the residue-two calculation
with a positive target. For \(a=-1\), the leading pair is
\((1,-1)\). Applying \(A^\eta\) gives nonzero first constants
one and minus one for residues zero and two. In residue one,
the first linear coefficient before applying \(\lambda\)
is \(m\), while the second constant is minus one. To see the
linear coefficient, the first two entries of the top linear
row of \(U_{3m+1}\) are \((-1-m,-1-2m)\), by expanding a
single square after \(m\) triples. The third entry of
\(u_{-1}\) has order one and the third column of the constant
run matrix is zero. The target row \(\lambda\) contributes
one more to the coefficient. Thus \(k=1\) and its coefficient
is \(m+1\) in this case.

## The error for a positive unit

The nonzero entries of \(R_{-1}\) are in rows and columns
2 and 3. Its row 2 entries start with \(-t^2,-t^2\).
The row 3 entries start with \(-t,t^2\). In particular
\(\lambda R_{-1}\) has order at least three.

If \(r>0\), the third column of \(U_r\) starts in degree one
and its linear coefficient is minus its constant second
column. Indeed \(-tM\) has third linear column
\((-1,0,0)^{\mathsf T}\) in the eigenbasis. In the power
only the first operation in action order can contribute
to this column through degree one. The identity
\(Ae_2=e_1\) gives the claim for all powers. It follows that
the two degree-two terms of the second column of
\(U_rR_{-1}\) cancel. All entries have order at least
two, and its degree-two coefficient is supported on the
third column alone. As a result
\[
             \nu(E_{-1,r}v_{\rm previous})\ge3
             \qquad (r>0).
\]
This is the extra degree needed when a positive unit has
two neighboring scalars of order one.

## Adjacent errors

Expand the trace by taking the principal part \(v_i\lambda\)
or the error \(E_{a_i,r_i}\) at each factor. The all-principal
term is the product of the scalars \(\lambda v_i\).
For a proper choice of errors, group them into consecutive
cyclic runs. A run of errors from \(i\) through \(j\) occurs
in the scalar \(\lambda E_j\cdots E_i v_{i-1}\). This
replaces the incoming principal scalar at \(i-1\) and
the outgoing scalars at \(i,\ldots,j\). The rank-one factors
between runs give the other principal scalars unchanged.

Each error has order at least one plus its outgoing
scalar order. For an error of order one the factor
is a bare \(K\) with \(r=0\), whose outgoing scalar
has order zero. All other errors have order at least
two. A run of two or more errors therefore exceeds the
sum of all removed orders, since the additional incoming
order is at most one. The all-error term exceeds the
principal order by the same comparison, with no incoming
scalar.

For a singleton error with \(a\ge0\), its order at least
three exceeds the two removed orders. For a singleton
positive unit with \(r>0\), the bound on
\(E_{-1,r}v_{\rm previous}\) gives the same conclusion.
For \(r=0\), the bound on \(\lambda R_{-1}\) suffices.
Thus only the all-principal term contributes at its
order \(\sum_i k_i\). Removing the factor scales gives
the exact pole formula.

## Checks

Lean verifies the strict bound for a run of adjacent errors.
The scalar table, column cancellation, and trace proof are
paper arguments. The short exact Laurent replay checks the
orders and coefficients of the scalars, the surviving
third-column error, and trace valuations for words with
consecutive units and higher positive powers.

~~~sh
python3 -B notes/exterior-square-trace.py
lake build +Proofs.ExteriorSquareTrace
lake env leanchecker Proofs.ExteriorSquareTrace
~~~
