# Continued-fraction transfers for paired negative intervals

Consider an action-ordered cyclic list consisting of a positive
turn \(H^{a_i}Q\), \(a_i\ge-1\), followed by a negative interval
\(V_iM^{r_i}\), \(r_i\ge0\). Each \(V_i\) is a possibly empty
product of the blocks \(JM^{3j}J\), \(j\ge0\). The number of
paired blocks and all their exponents are arbitrary. In
particular \(a_i=-1\) admits a positive unit \(K\).

The next coefficient in a weighted eigenbasis gives an explicit
two-by-two matrix for each interval. This yields a new cyclic
detection test for the paired class. An invertible interval can
contribute a nonzero matrix even when its trace contribution
vanishes at the tested order.

## The low error for any negative core

The directional error cancellation from the
[square proof](exterior-square-trace.md) has a broader source.
Let \(V\) be any nonempty product in \(H,J,M\) whose first
primitive in action order is \(J\) or \(M\). Normalize
its primal matrix by its minimum valuation and use the
adjusted primal coordinates. Its entire third column then
has order at least two.

Indeed in the scaled exterior factorization of the
[leading-plane proof](exterior-leading-planes.md), the upper-right
row \(f\) has positive order for any negative core. In the product
under consideration the rightmost primitive has upper-right
row of order at least three and lower-right block of
positive order. Block multiplication makes the full row
\(f\) have order at least two. Write \(s\) for the scale of
the exterior word and \(d\) for the order of its moving
residual. In the inverse formula scaled by \(t^{3s-d}\),
the top row involves \(f\) and a term of order at least
\(3s-d\). The determinant gives \(2d\le3s\), so
\(3s-d\ge2\). The inverse exterior and primal pairing
therefore makes the normalized primal third column
have order at least two.

Pass to the eigenbasis \(P\) used in the trace proof.
Since its third column is \(e_3-te_2\), the first linear
coefficient of the new third column is minus the constant
of the new second column. In particular, multiplying
the positive-unit error \(R_{-1}\) on the left by this
core still cancels the degree-two second-column term.
The leading error in degree two is minus the constant
second column of the core placed in column three.

## The two-dimensional leading actions

Put \(p_i=1\) if \(V_i\) is nonempty and zero otherwise.
The normalization weight of the interval is
\[
       w_i=r_i+\sum_{JM^{3j}J\text{ in }V_i}(3j+1).
\]
Write \(r_i=3m_i+\eta_i\), \(0\le\eta_i<3\). In the
adjusted primal frame its leading pair is
\(U_{\sum j} A^{\eta_i}\), with the same sign normalization
as for the square powers. Here
\(U_s=\left(\begin{smallmatrix}1&0\\-s&1\end{smallmatrix}\right)\).
An empty negative interval acts as identity.
In the eigenbasis, a nonempty interval has zero
third column at the leading order and its third row
is \(-p_i\) times its second row.

The principal scalar of the normalized combined factor
has the same order \(k_i\) and leading coefficient as it
does for the square run alone. The constant first row
of the paired blocks is \((1,0,0)\). Its first linear
coefficient has zero second and third entries, by the
[paired-unit coefficient calculation](exterior-parity-trace.md).
If a square scalar is delayed, the first constant of
its principal vector is zero and the second constant
is minus one. Multiplying by the paired blocks
preserves its first linear coefficient and its second
constant, and yields third constant \(p_i\).
Therefore, with \(e_i=\mathbf1_{a_i=-1}\), the possible
delayed scalar coefficients are
\[
 c_i=\begin{cases}
    m_i+1+\mathbf1_{a_i=0},& a_i\ge0,\
    m_i+1,& a_i=-1 .
 \end{cases}
\]

Use one fixed change of coordinates
\(W=\operatorname{diag}(t,1,1)\) on all the normalized combined
factors. After conjugating by \(W\) on the right and
\(W^{-1}\) on the left, remove the common order \(k_i\).
For \(k_i=0\) the constant matrix has first row
\((\epsilon_i,-\epsilon_i,0)\) and the other rows zero,
where \(\epsilon_i=\pm1\) is the leading scalar.
For \(k_i=1\) the result is integral at zero and its
constant matrix is
\[
  \begin{pmatrix}
    c_i-1&-(c_i-1)&-e_i\\
    -1&1&0\\
    p_i&-p_i&0
  \end{pmatrix}.
\]
The first column comes from the principal vector
and the second from multiplying it by the row
entry \(-t+O(t^2)\). The top entry of the third
column comes from the surviving positive-unit
error at degree two. In that case \(\eta_i=1\)
and the first coordinate of \(U_{\sum j} A e_2\)
is one. The two divisions by \(t\) in this row
bring that error to the constant order.

Represent the plane \(z=-p y\) by the pair \((u,y)\)
where \(u=x-y\). The delayed leading map sends the incoming
plane with parameter \(p_{i-1}\) to the plane with parameter
\(p_i\). Its two-coordinate matrix and the undelayed one
are respectively
\[
     \begin{pmatrix}c_i&e_i p_{i-1}\\-1&0\end{pmatrix},
     \qquad
     \begin{pmatrix}\epsilon_i&0\\0&0\end{pmatrix}.
\]
The undelayed image also lies in the designated outgoing
plane, since both its second and third coordinates vanish.

## Cyclic detection and its scope

If the product of the displayed two-by-two matrices is
nonzero, the rescaled three-dimensional leading product
is nonzero as well. The total extracted pole order is
\(\sum_i(a_i+2+w_i-k_i)>0\), since a delayed factor
has at least one square. The original Laurent matrix
is therefore nonidentity. This uses matrix coefficients
and also applies when the trace at that degree vanishes.

Each delayed transfer with \(e_i p_{i-1}=1\) has
determinant one. All other transfers have rank one and
use the first coordinate \(u\) as their row. As in the
[cyclic scalar criterion](exterior-leading-planes.md),
the product survives if there is no rank-one transfer,
or if there is at most one vanishing scalar between
consecutive rank-one transfers. The scalar in question
is the first coordinate after the intervening determinant-one
transfers act on the preceding outgoing column.

In particular the product survives if every determinant-one
transfer has \(c_i\ge2\). It preserves
\(u>0\) and \(-u\le y\le0\), since its first coordinate is
\(c_i u+y\ge u\). A delayed rank-one transfer with
\(c_i\ge1\) preserves the same inequalities. An undelayed
reset sends the pair to a nonzero multiple of \((1,0)\).
Overall signs are immaterial. A potential kernel word
in this family therefore needs at least two vanishing
intervals between rank-one transfers, each containing a
determinant-one transfer with \(c=1\).

For example use two positive units, followed in action order
by \(J^2(JM^3J)M\) and \(J^2M^4\), respectively. Both
transfers have determinant one, with \(c=1,2\). The trace
of their product is zero at the tested degree, while their
matrix product is invertible. The signed turn sum is minus
twelve, so this example is in the cyclic folding form.

There is a separate exact cancellation in
\((J^2 M K\, M K)^2\). Alternating the two interval types
gives a rank-one reset followed by the determinant-one
transfer with \(c=1\). The first coordinate then vanishes.
Both reset intervals vanish, so the full leading matrix
in this normalization is zero. The next change of weights
recovers that example and permits arbitrarily many such
cancellations under an explicit condition.

## A second change of weights for delayed positive units

Suppose now that every positive is \(K\) and every square
count is \(3m+1\). All factors are delayed with \(k=1\).
Use their rescaled matrices from the preceding section.
If every interval has paired units, the first transfer test
already applies. Otherwise group the cyclic list into
segments ending at each interval with \(p=0\).
Between the start and end of such a group all interior
intervals have \(p=1\).

Two first-order identities control the groups. In the
rescaled eigenbasis, an unpaired interval has
\(z'=t y'+O(t^2)\) in its output for every input.
Indeed the normalized square run has third linear row
\((-1,0,0)\) when its length is one modulo three. This
comes from the final square, with the remaining
constant pair matrix a signed identity. Hence the
principal vector's third entry starts with \(-t\)
and contributes \((-t,t,0)\) in the third row after
rescaling. The degree-two error has zero third row,
so the third row is \(t\) times the constant second
row through degree one.

The second identity holds for either type of interval.
It sends \((1,1,t)^{\mathsf T}\) to \(-t e_1+O(t^2)\).
For this calculation strengthen the previous error
bound when the first primitive is \(M\). Its scaled
exterior upper-right row starts in degree four, and
its lower-right block starts in degree three. The
full pivot row therefore starts in degree four.
The first two entries of the normalized adjusted
primal third column involve that row alone, so
they also start in degree four. Because
\(P(e_3+t e_2)=(t^3,0,1+t)^{\mathsf T}\), the eigenbasis
matrix's entries satisfy \(V_{13}+tV_{12}=O(t^3)\).
The top entry of the second error column is
\[
     -t(1+t)\bigl(tV_{12}+(1+t^2)V_{13}\bigr)=O(t^4),
\]
using the exact unit residual of the
[square trace proof](exterior-square-trace.md).
The other two entries of that error column are
already of order at least three. For the principal
part, the second entry of \(\lambda\) is
\(-t-t^3\). After the \(W\) rescaling and division
by \(t\), the first and second columns therefore
sum to \(O(t^2)\). The constant third column
is \(-e_1\), giving the asserted input identity.

At group boundaries use the coordinates
\((u,y,z')=(x-y,y,z-ty)\). The final unpaired
interval guarantees that the whole third output row
of each group is \(O(t^2)\).
On the plane \(z'=0\), the leading pair action
starts by a rank-one reset to \((c,-1)\) times
its input \(u\). The remaining leading maps in
the group are determinant-one transfers. Write
\(A\) for their product. The leading first pair
column is \(v=A(c,-1)^{\mathsf T}\).
The leading second column is zero, and its first
linear coefficient is \(w=A(-1,0)^{\mathsf T}\)
by the identity on \((1,1,t)\) and propagation
through the remaining leading maps.
Call a group cancelled when \(v_1=0\).
Since \(\det[v,w]=-1\), in that case
\(v_2w_1=1\). In particular the top linear entry
of the second column and the lower constant of
the first are both nonzero.

Adjoin a formal variable \(s\) with \(t=s^2\).
In the group-boundary coordinates conjugate every
group by \(\operatorname{diag}(s,1,s^2)\), with the
inverse on the left. For a cancelled group remove
one further common \(s\). These matrices are
integral at \(s=0\). The third row of each
constant matrix vanishes, by the order-two
bound in \(t\) before the change of weights.
On the first two coordinates the leading actions are
\[
   \begin{pmatrix}v_1&0\\0&0\end{pmatrix}
         \quad\text{for an uncancelled group},
   \qquad
   \begin{pmatrix}0&w_1\\v_2&0\end{pmatrix}
         \quad\text{for a cancelled group}.
\]
The latter is an invertible swap up to signs.
Every original interval extracted at least one
degree in \(t\), so removing at most one \(s\)
per group still leaves a pole whenever these leading
actions have nonzero product.

Consequently this second test detects the word if all
groups are cancelled. It also detects a cyclic word
with at most one odd-length run of cancelled groups
between consecutive uncancelled groups, by cutting at
that run. Each remaining even run carries the first
axis back to itself. The example \((J^2 M K\, M K)^2\)
has two cancelled groups and is detected here.
The exact replay also checks a cancelled group whose
determinant-one transfers have coefficients greater
than one.

## Checks

Lean verifies the plane restrictions, invertibility of
the determinant-one transfer, the stated inequality
region, and the determinant that controls a cancelled
group. The Laurent and valuation arguments above are
paper proofs. The short exact replay checks the factor
formulas, the trace tie, and the half-order repairs.

~~~sh
python3 -B notes/exterior-paired-square-trace.py
lake build +Proofs.ExteriorPairedSquareTrace
lake env leanchecker Proofs.ExteriorPairedSquareTrace
~~~
