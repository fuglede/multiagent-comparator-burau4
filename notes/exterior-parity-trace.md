# Trace poles for mixed square runs

In the folding convention let \(M=H^2T^{-1}\) and \(Q=H^2T\).
Collect a cyclic matrix word as a list of runs \(M^{r_i}\) with
a separator after each run in action order. The separators are
\(H^a\), \(a\ge1\), or \(H^bQ\), \(b\ge0\). Two conditions on
this list suffice for the trace to have a pole at zero.

- Every run length is \(3m+2\), every \(H\)-only separator has odd
  weight, and every positive separator has even extra weight \(b\).
  The grouped separators below also allow any odd positive magnitude,
  including the unit. Paired negative units can extend the runs under
  the conditions stated below. The number of runs is unrestricted.
- The local defect bounds below hold. This permits arbitrary
  run lengths and both parities of either type of separator.

The first condition covers exact zeros between weights at
runs of length two. The second permits a large delay where
the neighboring separator has enough vanishing in its
nonprincipal entries.

When the signed turn sum is divisible by four, these words
are in the cyclic turning form of the
[folding transfer](free-group-ping-pong.md).
In the first condition a weight-only separator joins the
adjacent square turn into a negative turn of magnitude \(a+2\),
and the positive separators have magnitudes \(b+2\).
For example, \(H^2QM^2 H M^2 H^4QM^2\) has sign sum minus
four and uses larger powers on both orientations.

## Coefficients in the eigenbasis of the weight

Use the matrix \(P\) from the
[trace matching proof](exterior-trace-matchings.md).
Scaling an \(H^a\) by \((-t)^a\) gives
\(D_a=\operatorname{diag}(1,(-t)^a,t^{2a})\) in this basis.
The eigenbasis matrix of \(-(1+t)t^2Q\) is exactly
\[
   C=\begin{pmatrix}
      1&-t-t^3&-t^3\\
      t&-t^2+t^3&t^3\\
      -t^3&-t^3-t^5&t^4
      \end{pmatrix}.
\]
Use \(D_b C\) for the normalized positive separator \(H^bQ\).
The term \(1+t\) is a unit at zero and does not affect an
order comparison.

Write \(U_m=P^{-1}(t^{3m+2}M^{3m+2})P\) for a run of length
\(3m+2\). At zero it has first-two-coordinate matrix
\[
       A^2=\begin{pmatrix}0&1\\-1&-1\end{pmatrix},
       \qquad A=\begin{pmatrix}1&1\\-1&0\end{pmatrix},
\]
and its entire third row and column vanish there.
Its \((1,1)\) entry is identically zero for \(m=0\), and for
\(m>0\) it starts with \(mt\). For the first derivative,
\(-tM\) acts on the first two adjusted primal coordinates
through degree one by
\[
 A+t\begin{pmatrix}-1&-1\\1&1\end{pmatrix}.
\]
The third column in those two rows has order at least
two. Its cube is
\(-I+t\left(\begin{smallmatrix}2&1\\-1&1\end{smallmatrix}\right)+O(t^2)\)
in the pair, and its square has zero first linear
coefficient at \((1,1)\).
Taking \(m\) triples followed by two squares gives derivative
\(m\) in that entry after the sign normalization. The
first row of \(P^{-1}\) agrees with \(e_1^{\mathsf T}\)
through degree one, so the coefficient is unchanged in the
eigenbasis. The exact multiplication for two squares gives
the identically zero case.

## The parity criterion

Expand the normalized cyclic trace as a sum over sequences of
matrix indices. Any nonzero term using index 3 can be improved
by replacing every index 3 with index 2. At a square run,
each entry touching 3 has positive order. After replacement
the affected entries are among \((1,2),(2,1),(2,2)\), all
of order zero. At a weight separator, the diagonal term
changes from order \(2a\) to \(a\). At a positive separator,
the entry orders are
\[
   \begin{pmatrix}
      0&1&3\\
      b+1&b+2&b+3\\
      2b+3&2b+3&2b+4
   \end{pmatrix}.
\]
Replacing 3 with 2 strictly decreases every affected entry in
this table. Thus only the first two indices occur at the
least candidate degree.

For these two indices every nonzero run entry has positive
leading coefficient in its first row and negative leading
coefficient in its second. The separator after that run
cancels this row sign. An odd \(H\) weight has diagonal sign
minus one on index 2. A positive separator with even extra
weight has signs plus in column 1 and minus in column 2,
with the same signs in both rows. Every nonzero least-degree
term therefore has positive coefficient.

The all-2 sequence is available. Its cost is \(a\) at a
weight or \(b+2\) at a positive separator, and zero at each
run. Thus the least normalized trace order is at most the
sum of the separator scales. Removing all scales puts the
trace in degree at most \(-\sum_i r_i<0\).

## The local defect criterion

The same eigenbasis gives a second proof when scalar
contractions at the separators survive. Let \(e=e_1\).
Write each normalized separator as
\[
             u_i\lambda_i+t^{d_i}R_i
\]
with \(R_i\) integral at zero. For \(D_a\) use
\(u_i=e,\lambda_i=e^{\mathsf T},d_i=a\).
For \(D_b C\) use its first column and row
\[
    u_i=(1,(-1)^b t^{b+1},-t^{2b+3})^{\mathsf T},
    \qquad \lambda_i=(1,-t-t^3,-t^3),
    \qquad d_i=b+3 .
\]
The defect order follows by subtracting the first column
times the first row of \(C\). The nonzero entries of the
remaining lower-right block start in degree at least three.
Multiplication by \(D_b\) adds at least \(b\) there.

For a run of length \(r\) connecting a source separator
on its right to a target separator on its left, let \(k\)
be the order of \(\lambda_{\rm target} (t^rM^r)u_{\rm source}\)
in the eigenbasis. The orders are as follows.

| Run | Boundaries | Scalar order \(k\) |
| --- | --- | --- |
| \(r\not\equiv2\pmod3\) | any | 0 |
| \(r=3m+2,\ m>0\) | any | 1 |
| \(r=2\) | target positive | 1 |
| \(r=2\) | target weight, source \(H^bQ\) | \(b+1\) |
| \(r=2\) | both weights | infinite |

The regular residues use the nonzero \((1,1)\) entry
of \(A^r\). In the residue-two case, the first linear
coefficient of the scalar is
\(m+\mathbf 1_{\rm target\ positive}
     +\mathbf 1_{\rm source\ Q}\).
The contribution from the target comes from its \(-t\)
entry on the second coordinate of \(U_m e\), which has
constant minus one. The last contribution occurs only for
the source with \(b=0\). For the remaining length-two
case \(U_{0,11}=0\) exactly. A positive source then contributes
its second entry at degree \(b+1\), with a unit
\((1,2)\) coefficient in \(U_0\), and its third entry
starts later. A weight source leaves the scalar identically
zero.

Suppose all orders are finite and each \(d_i\) exceeds the
sum of the two \(k\)'s at the runs adjacent to that separator.
Then the normalized trace has exact order \(\sum k\).
Using the rank-one term at every separator gives the product
of the contraction scalars. In any other term, extract
each scalar whose endpoints both use their rank-one term.
Every scalar omitted touches a separator using a defect.
The sum of the defect orders exceeds the sum of the orders
of omitted scalars, even after counting an omitted scalar
at both endpoints. All remaining entries are integral at
zero. Hence every other trace term has greater order.

Each \(d_i\) is at most twice the separator scale. Summing
the strict local inequalities shows that \(\sum k\) is
less than the sum of the separator scales. This gives a pole
after removing the scales of the separators and the runs.
For instance, this covers nonexceptional gaps with all
\(H\)-only weights at least three regardless of parity, with
the stated stronger local bound next to a delayed
\(H^bQ\) source at a length-two gap.

## Separators containing an odd positive turn

The parity criterion also permits a third type of separator
\[
                  H^c M^{3m+2} H^b K ,
                  \qquad K=HT ,
\]
where \(b\) is even. Its positive turn has magnitude \(b+1\).
Here \(c\) is even if \(b=0\) or \(m=0\), and odd if
\(b>0\) and \(m>0\). This separator consumes its own
square run in addition to the run immediately to its
right in the parity criterion.

The normalized matrix of \(K\) in the eigenbasis is
\[
C_K=D_1^{-1}C
   =\begin{pmatrix}
        1&-t-t^3&-t^3\\
        -1&t-t^2&-t^2\\
        -t&-t-t^3&t^2
      \end{pmatrix}.
\]
For \(b=0\), the matrix \(-U_m C_K\) has leading terms
in its first two coordinates
\[
 \begin{pmatrix}1&-t\\(m+1)t&-(m+1)t^2\end{pmatrix}.
\]
To see the coefficient \(m+1\), the linear terms of the
first two entries in the second row of \(U_m\) are
\(m+1,2m+2\). This follows from the first jet of the square
and cube of \(-tM\). The linear term in entry \((2,3)\)
is one, and in the third row the linear coefficients are
\((-1,-1,0)\). Indeed the leading matrix of \(-tM\) in the
eigenbasis vanishes in its third row and column. When
taking powers, a linear entry in the third column or row
therefore comes only from the initial or final factor,
respectively. Their values for \(3m+2\) steps are obtained
from the single-step column \((-1,0)^{\mathsf T}\) and row
\((-1,0)\) multiplied by \(A^{3m+1}\) and the normalization sign.
Multiplication by \(C_K\) now gives the displayed pair
and the entry order lower bounds
\[
     \begin{pmatrix}0&1&2\\1&2&2\\2&3&3\end{pmatrix}.
\]
For the third row, the equal first linear coefficients
of its first two entries cancel in column 1 at degree one
and in column 2 at degree two. The extra \(D_c\) adds \(c\)
and \(2c\) to the orders of rows 2 and 3.

For \(b\ge2\) even, use \(U_m D_b C_K\). The first and
second entries in its second row start with \(-1\) and
\(t\). If \(m>0\), the first row starts with \(mt\) and
\(-mt^2\) in those columns. If \(m=0\), it starts with
\(-t^b\) and \(t^{b+1}\) because \(U_{0,11}=0\) exactly.
Multiplying by \(D_c\) and an overall minus sign when
\(m=0\) gives the column signs of the other positive
separator. With \(k=1\) for \(m>0\) and \(k=b\) for
\(m=0\), the order lower bounds after \(D_c\) are
\[
     \begin{pmatrix}
          k&k+1&k+2\\
          c&c+1&c+3\\
          2c+1&2c+2&2c+4
       \end{pmatrix}.
\]
They follow from the displayed \(C_K\), with the last row
of \(U_m\) of positive order.

The first two rows and columns have the same column sign
pattern as an even positive separator in either case.
Replacing 3 with 2 in the bounds can only lower an
entry order. The ordinary square run adjacent to every
separator supplies a strict improvement when this replacement
touches a third index. Thus the sign proof still applies.
The all-2 costs of the new separator are \(c+2\) for \(b=0\)
and \(c+1\) for \(b\ge2\), each at most its total scale.
For example \(H M^5 H^2K M^8\) has sign sum minus twelve
and is detected by this grouped separator with \(c=1,b=2,m=1\).

## Extending a run by paired negative units

Let \(V\) be a nonempty product of \(JM^{3j}J\) with \(j\ge0\),
and replace a run \(M^{3m+2}\) by \(V M^{3m+2}\).
Its normalized two-coordinate leading matrix is
\[
       \begin{pmatrix}0&1\\-1&-1-s\end{pmatrix},
       \qquad s=\sum j .
\]
The third column remains zero at order zero. The third row at
that order is minus the second in the eigenbasis, since
the final primitive operation is \(J\). The first linear
coefficient of entry \((1,1)\) is still \(m\).

For the last claim, the upper pair of the primal matrix is
obtained by transposing and reversing the adjugate of the
exterior residual, as in the
[leading-plane derivation](exterior-leading-planes.md).
For the first two primal rows and columns the formula holds
before taking the leading coefficient. Those entries are the
residual multiplied by its pivot, determinant sign, and the
appropriate monomial. For one paired-unit block the
[paired-unit jets](exterior-mixed-square-runs.md) therefore
give leading matrix \(\left(\begin{smallmatrix}1&0\\-j&1\end{smallmatrix}\right)\)
and zero first linear coefficient in its top-right entry.
Its normalized primal third column has zero constant and
linear terms, since those entries involve the exterior
nonfirst pivot row, whose order is at least three.
The top pair row is unchanged through degree one by passing
to \(P\). The first row of \(P^{-1}\) differs from
\(e_1^{\mathsf T}\) at order two, and the third column
contributes no first linear term. These properties persist
for a product of the paired blocks because their constant
pair matrices are lower triangular. The normalized \(V\)
thus leaves the order-one coefficient of \((1,1)\) in
the following \(M^{3m+2}\) equal to \(m\).

In the parity criterion, this extended run can precede a
weight separator, an even positive separator, or a grouped
odd separator with \(b\ge2\). The replacement of third
indices is still nonincreasing at the extended run. It is
strict for an input index 3, and for an output index 3 the
following separator gives strict improvement. These
separator types have strict improvement on their affected
input column, including the diagonal replacement at
a weight. The grouped positive unit with \(b=0\) has an
equality in that column, so this argument requires the
listed separator types.

For \(m>0\) the first two rows have the required signs.
For \(m=0\) there are two further cases. If every paired
block is \(J^2\), the \((1,1)\) entry is exactly zero.
In the adjusted primal frame
\[
        tJ^2=\begin{pmatrix}
                 1&0&-t^3+t^4\\
                 0&1&t^3-t^4\\
                 0&0&t^3
               \end{pmatrix}
\]
fixes the first row of \(P^{-1}\). The entry then vanishes
by the identity for \(M^2\). Otherwise one can use the
extended run before an even or grouped larger odd positive
separator. Its \((1,1)\) entry starts in degree at least
two. A least term cannot use it, since switching the output
to 2 uses a unit run entry and raises the next separator's
column order by only one. The remaining least terms are
sign-coherent. The all-2 bound still applies since the
extension adds positive scale and the \((2,2)\) entry
still has order zero. For example,
\(H^2 Q J M^6 J M^5\) is covered and has signed sum minus
twelve.

### Scalar orders with paired units

The local defect criterion can also use these extended runs,
with arbitrary length \(r\) for the terminal square power in
\(V M^r\). When \(r\not\equiv2\pmod3\) the \((1,1)\) constant
is nonzero. When \(r=3m+2\) and \(m>0\), the order-one
formula is unchanged because the leading first column of
the pair is still \((0,-1)^{\mathsf T}\) and the top-right
constant is still one.

For \(r=2\) and \(s>0\) the first quadratic coefficient of
the \((1,1)\) entry is \(-s\). To see this, in one paired
block \(JM^{3j}J\), the exterior residual's normalized
\((1,2)\) quadratic coefficient comes from degree three
in \(L E^{3j} L\) in the
[moving residual notation](exterior-mixed-square-runs.md).
Only the terms through degree one of \(E^{3j}\) matter,
since the top row of the left unit and the second column
of the right unit have order one. The corrections to
those unit entries begin too late to contribute.
The row \((t,t-t^2)\) times the column \((t-t^2,-t)^{\mathsf T}\)
has zero coefficient in degree three. The linear correction
from the square triples contributes
\[
      -j(1,1)
        \begin{pmatrix}-1&1\\-1&-2\end{pmatrix}
        (1,-1)^{\mathsf T}=j
\]
after removing the common sign \((-1)^j\).
The normalized primal \((1,2)\) quadratic coefficient is
therefore \(j\). Passing to the eigenbasis adds two terms in
degree two from the first and second diagonal constants,
which are both one and cancel. Its top-third entry has
order at least three, since the primal nonfirst pivot
row contributes in degree three and the eigenbasis's
second coordinate in its third column has order one.
The top-right quadratic coefficients thus add through
products of the paired blocks. Multiplying by the
first column of normalized \(M^2\) gives \(-s\).

For \(r=2,s>0\), a positive target or a plain \(Q\) source
gives delay one as before. In the remaining cases the
delay is two. The \(-s\) term survives for a weight source
and for a positive source with \(b\ge2\). At \(b=1\) the
source contributes another minus one at that degree.
For \(s=0\) the earlier length-two table applies because
the scalar entry is exactly zero through \(V\).
These orders can be used in the same strict local
inequalities at every separator.

## Checks

Lean verifies the order comparisons for third indices,
the parity signs, positivity of the sum of least terms,
and the strict sum of defect allowances. The exact script
checks the matrix inputs and compares the two-mode or
scalar predictions to direct Laurent traces on short
examples. The cyclic trace reductions above are paper
arguments.

~~~sh
python3 -B notes/exterior-parity-trace.py
lake build +Proofs.ExteriorParityTrace
lake env leanchecker Proofs.ExteriorParityTrace
~~~
