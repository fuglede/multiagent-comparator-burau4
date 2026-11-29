# Recovering several leading cancellations in the trace

In the primal frame of the
[leading-plane calculation](exterior-leading-planes.md), put
\[
 E=Q M^3 J M J M^2 Q,\qquad B_m=M^3 J M^{3m}J
 \quad (m\ge0).
\]
Every nonempty product of factors \(H^h E B_m\), with arbitrary
\(h\ge1\), has a pole in its trace at \(t=0\). In particular
the number of factors and the number of occurrences of the tied
case \(m=6\) are unrestricted. The previous two-zero example is
the product of two copies of \(H E B_6\).

For an action-ordered list \((h_i,m_i)\), let \(Z\) count its
vertices with \(m_i=6\). Join vertex \(i\) to the next cyclic
vertex if both have \(m=6\) and \(h_i=1\). Let \(r\) be the
maximum number of such edges with disjoint endpoints. A singleton
has no edges, and for two vertices the two cyclic edges are
considered separately. The exact trace valuation is
\[
          Z-r-\sum_i(h_i+3m_i+12).
\]
The signed turn transfer applies whenever
\(\sum_i(11+3m_i)\equiv0\pmod4\), since the signs in each
block sum to \(-(11+3m_i)\).

## Exact input coefficients

Use the columns of
\[
 P=\begin{pmatrix}1&t^2&0\\0&1&-t\\0&1&1\end{pmatrix}
\]
as an eigenbasis. Its determinant \(1+t\) is a unit at zero.
The scaled matrix of \(H\) in this basis is
\[
              P^{-1}(-tH)P=\operatorname{diag}(1,-t,t^2).
\]
Put \(F_m=t^{3m+12}E B_m\) in the primal frame. The
leading plane formula gives
\[
 F_m(0)=\begin{pmatrix}6-m&1&0\\-1&0&0\\0&0&0\end{pmatrix}.
\]
For the sign in this identity, \(B_m\) has weight \(3m+4\).
Its exterior residual constant is \((-1)^{m+1}U_m\) and its
pivot constant is one. Its primal determinant is also
\((-1)^{m+1}\). Thus its normalized primal action is \(U_m\)
on the pair and its third row equals its second row.
Multiplying by the known leading coefficient of \(E\) gives
the formula.

Write \(G_m=P^{-1}F_mP\). Since \(P e_1=e_1\) and the
first row of \(P^{-1}\) is \(e_1^{\mathsf T}+O(t^2)\),
the next coefficient in its first entry agrees with that
of \(F_m\). The short exact Laurent replay gives
\([t](G_6)_{11}=34\). In full, the constant coefficient is
\[
 G_m(0)=\begin{pmatrix}6-m&1&0\\-1&0&0\\1&0&0\end{pmatrix}.
\]
Thus its \((1,1)\) entry has order zero and coefficient
\(6-m\) when \(m\ne6\), and order one and coefficient 34
when \(m=6\). The entries \((1,2),(2,1),(3,1)\) have
coefficients \(1,-1,1\) at zero. All other entries vanish
at zero.

## The lowest trace terms are matchings

After scaling every factor, the trace is that of a product
of \(D_h G_m\), where \(D_h=\operatorname{diag}(1,(-t)^h,t^{2h})\).
Expand in cyclic sequences of matrix indices. The index after a
factor specifies the row of its \(D_h G_m\) entry. Transitions
from index 1 to index 1 have order zero or one by the
\((1,1)\) calculation. Call those monomer terms.

A run of \(L\) indices different from 1, between two indices
equal to 1, costs at least \(2L-1\). Each row shift costs
at least one and each of the \(L-1\) transitions within the
run costs at least one more. For \(L\ge3\) replacing the run
by index 1 costs at most \(L+1<2L-1\). A length-two run can
tie the three affected monomers only when both indices are 2,
both row shifts are one, and all three monomers have order one.
Even then, using just one index 2 costs one for its two
affected factors, followed by one monomer of order one. This
is strictly cheaper. A single index 3 costs at least three
including its transition back to 1, so it loses to the two
affected monomers. A cyclic sequence using only indices 2 and
3 costs at least twice the number of factors, while the
all-1 sequence costs at most the number of factors.

Consequently the smallest candidate order comes from isolated
indices 2. An index 2 after factor \(i\) replaces the two
adjacent monomers at \(i,i+1\). This is a dimer on that edge,
with order \(h_i\) and coefficient \((-1)^{h_i+1}\).
The dimers have disjoint endpoints. Keeping both monomers
costs their total order, which is at most two. A dimer with
\(h_i=1\) between two vertices with \(m=6\) saves one and
has coefficient one. All other dimers either tie or cost more.
This gives the minimum candidate order \(Z-r\). Each term
at that order uses a maximum set of the saving edges and
some disjoint tied dimers on the remaining vertices.

## The tied terms have a common sign after summation

Fix a maximum set of saving edges. The reference coefficient
of its term with no further dimers is
\[
             34^{Z-2r}\prod_{m_i\ne6}(6-m_i).
\]
This integer is nonzero and independent of the choice of
maximum set. Dividing by this reference coefficient, a tied
dimer receives the weight of its coefficient divided by the
two replaced monomer coefficients. A tied edge with \(h_i=2\)
joins two vertices with \(m=6\) and has weight \(-1/34^2\).
A tied edge with \(h_i=1\) joins one such vertex to a vertex
with \(m\ne6\), and has weight \(1/(34(6-m))\).
Every weight is strictly greater than \(-1/4\).

The residual graph consists of paths, a whole cycle, or
isolated vertices. On a path the total matching weight after
adding an edge of weight \(w\) is \(P_j=P_{j-1}+wP_{j-2}\).
The empty and one-vertex values are one. The inequality
\(w\ge-1/4\) preserves \(P_j\ge P_{j-1}/2>0\) by induction.
For a cycle, cut one edge of weight \(w\). Adding it back
gives the path value plus \(w\) times the value on the path
with both endpoints deleted. The original path value is at
least one quarter of that smaller-path value by extending
one endpoint at a time. The whole cycle value is positive
since \(w>-1/4\). For two parallel edges the value is
\(1+w_1+w_2>0\). The weight sums multiply over components.

Therefore each maximum set contributes the same reference
coefficient times a positive rational. Summing over the
maximum sets preserves the nonzero sign. This proves that
the first nonzero trace coefficient occurs at \(Z-r\) in
the scaled product. Removing the factor scalings yields the
stated valuation, which is negative for every nonempty list.

## Verification

Lean checks the path positivity recurrence, the endpoint
estimate used to close a cycle, and the two-edge cycle.
The coefficient and matching reductions above are paper
arguments. The exact Laurent script checks the input jets
and compares direct trace multiplication with a short
matching recurrence for examples with one or several
cancellations, including ties of both signs.

~~~sh
python3 -B notes/exterior-trace-matchings.py
lake build +Proofs.ExteriorTraceMatchings
lake env leanchecker Proofs.ExteriorTraceMatchings
~~~
