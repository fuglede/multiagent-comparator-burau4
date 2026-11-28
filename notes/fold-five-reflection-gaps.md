# Excluding five odd gaps by Laurent endpoints

Use the three involutions \(S,U,T\), with \(a=US\) and \(b=ST\)
in the even folding subgroup. Fix a color \(T\) and cut a cyclic
odd word at each odd-length gap between its appearances. Five odd
gaps give a word
\[
G=K_0S K_1S K_2S K_3S K_4S,\qquad
K_i\in K\setminus\langle a\rangle,\quad K=\langle a,T\rangle.
\]
The intervening even gaps are nonzero powers of \(a\). The
[plane stabilizer](fold-three-reflection-gaps.md) makes the plane
off-diagonal entries of each turn nonzero. The [Nielsen kernel
invariance](../Proofs/Nielsen.lean) makes the square test equivalent
under any permutation of the colors.

We exclude an involution in this five-gap family with no bound on
the number of letters or the lengths of the arcs. The paper argument
reduces the problem to a system of linear support constraints.
[Lean checks the contradiction for integer degrees](../Proofs/FiveGapWidths.lean).
The Z3 replay also checks infeasibility over the reals.

## Normalization and the first two endpoint coefficients

Use the [integral frame](fold-hnn-orbit.md) with \(z=-t\),
\(s=t+t^{-1}\), \(p=s-1\), \(q=1-t\), and
\(J=\operatorname{diag}(1,1,s)\). A bar denotes Laurent inversion
and \(^*\) its composition with transpose. The matrices are
\[
A=\operatorname{diag}(z^{-1},z,1),\qquad
T=\begin{pmatrix}1&0&0\\0&p&s\bar q\\0&q&-p\end{pmatrix}.
\]
The matrix \(S\) swaps the first two coordinates. If the displayed
odd product is an involution, it is a reflection. Its determinant
is \(-1\) and its specialization at \(t=-1\) fixes
\((1,1,-1)^{\mathsf T}\), so the matrix cannot be \(-I\).
Then \(I-G\) has rank one, and \(JG=G^*J\).

Write \(z^{\ell_i}\) for the first-line character of \(K_i\).
The cyclic equations \(v_i+v_{i+1}=\ell_i\) have a half-integer
solution because the cycle has odd length. Extend the ring by
\(z=x^2\) and replace \(K_iS\) by
\(A^{v_i}K_iS A^{-v_{i+1}}\). This conjugates the full product and
sets all first-line characters to one. The new arcs have the form
\[
K_i=A^{m_{i,0}}T A^{m_{i,1}}T\cdots T A^{m_{i,r_i}},
\qquad \sum_j m_{i,j}=0,\quad r_i\ge1.
\]
The internal powers are nonzero integers, while the two external
powers may be half-integers. The fractional parts of all exterior
powers agree modulo one because \(v_i+v_{i+1}\) is an integer.

Write the plane block as
\[
\begin{pmatrix} d_i & b_i\\ c_i & e_i\end{pmatrix},\qquad
b_i=-s\delta_i\bar c_i,\quad e_i=\delta_i\bar d_i,\quad
\delta_i=\det K_i\in\{1,-1\}.
\]
Set
\[
 H_i=r_i-\sum_{0<j<r_i}\min(m_{i,j},0),\qquad
 L_i=r_i+\sum_{0<j<r_i}\max(m_{i,j},0),\qquad
 S_i=H_i+L_i .
\]
The support intervals in degrees of \(z\) of \(d_i,c_i\) are
\[
[-L_i,H_i],\qquad [-H_i+1+m_{i,r_i}, L_i+m_{i,r_i}],
\]
respectively. Both endpoints of each plane entry have coefficients
of magnitude one. These facts follow by selecting the unique
maximizing or minimizing plane coordinate at each interior power.
At infinity every entry of the plane matrix of \(T\) has degree
one. At zero the lowest degrees are \(-1+\text{row}-\text{column}\),
with plane indices starting at zero. The row and column corrections
telescope under multiplication.

In the variable \(z\), the highest and next coefficients of every
entry of the plane matrix of \(T\) agree, and the lowest and next
coefficients also agree. After the endpoint degree shifts at zero,
the two coefficient matrices at each end are both
\(\bigl(\begin{smallmatrix}-1&-1\\1&1\end{smallmatrix}\bigr)\).
For the next coefficient of a whole turn, changing any of the
\(r_i\) copies of \(T\) to its next coefficient contributes one
copy of the leading coefficient. Changing the selected coordinate
at a single interior power of absolute value one also loses just one
degree and reverses the sign of that contribution. There are no
other paths at that distance from the leading term. Consequently the
ratio of the next coefficient to the leading coefficient at either
end, for every plane entry, is
\[
\kappa_i=r_i-\#\{j:0<j<r_i,\ |m_{i,j}|=1\}
=1+\#\{j:0<j<r_i,\ |m_{i,j}|\ge2\}\ge1.
\]
Here next always means one full degree of \(z\) inward. The entries
used in \(G_{11}\) and \(G_{12}\) have integral degrees of \(z\):
the off-diagonal entries of each plane block occur in pairs, and
their possible half-integer parts agree.

## Cyclic support inequalities

Read indices modulo five. Let \(G_i\) be the cyclic product starting
at \(K_iS\), and let \(E_i=\deg(1-(G_i)_{11})\). Define
\[
 x_i=m_{i+1,r_{i+1}}+m_{i+3,0},\qquad
 H=\sum_i H_i,\quad L=\sum_i L_i.
\]
The sum of the phases is \(\sum_i x_i=H-L\), because the sum of
the two exterior powers of any normalized arc is \(H_i-L_i\).
Put
\[
 a_i^+=x_i-L_{i+2},\quad a_i^-=-x_i-H_{i+2},\qquad
 P_i^\pm=\max(0,a_i^\pm).
\]

For a rotation, abbreviate \(j=i+1,k=i+2,l=i+3,m=i+4\).
Matrix multiplication gives
\[
(G_i)_{12}=d_jd_l+b_je_kc_l,
\qquad
(G_i)_{11}=b_jc_kd_m+d_jb_lc_m+b_je_ke_lc_m.
\]
The two-term \((1,2)\) entry has union span
\(S_j+S_k+S_l+P_i^++P_i^-\). It is nonzero, since its value
at \(t=1\) is one. The three-term \((1,1)\) entry is divisible
by \(s\), so \(1-(G_i)_{11}\) is nonzero and reciprocal,
with degree \(E_i\ge0\). The swap sends \(e_2\) to \(e_1\)
under the factor \(K_iS\), giving
\((G_i)_{22}=(G_{i-1})_{11}\). The first principal rank-one
minor therefore gives
\[
 E_{i-1}+E_i=\operatorname{span}((G_i)_{12})
 \le S_j+S_k+S_l+P_i^++P_i^- . \tag{1}
\]

The widest term of \((G_i)_{11}\) is \(W=b_je_ke_lc_m\),
with span \(S_j+S_k+S_l+S_m\). Measured outward from its
high endpoint, the two shorter terms have offsets
\(a_i^+,a_{i+1}^+\). At the low end the outward offsets are
\(a_i^-,a_{i+1}^-\). The resulting outer endpoints, expressed
as high degree and negative low degree, are
\[
 U_i^+=L-L_i+x_{i+3}+\max(P_i^+,P_{i+1}^+),\qquad
 U_i^-=H-H_i-x_{i+3}+\max(P_i^-,P_{i+1}^-).
\]
These formulas follow by substituting the plane support intervals
above into each product, using
\(m_{j,0}+m_{j,r_j}=H_j-L_j\).

For two offsets \(a,b\), let \(\operatorname{tie}(a,b)\)
mean that the maximum of \(0,a,b\) is attained at least twice.
If there is no tie, the outer coefficient survives. If all
three terms tie, their coefficients of magnitude one cannot sum
to zero. If exactly two terms tie, there are two cases.

- If the two shorter terms tie beyond \(W\), then \(a=b>0\).
  We allow arbitrary additional loss in this case.
- If \(W\) ties with exactly one shorter term, the other offset
  is strictly negative. Even if the leading coefficients cancel,
  the next coefficient of the tied terms differs by \(\pm\kappa_u\),
  where \(u\) is the omitted arc in the shorter term. It is
  nonzero. To cancel it too, the third term must start exactly
  one degree inward.

Thus a loss of more than one degree is possible only if
\[
 \operatorname{deep}(a,b)\;:\!
 (a=0\land b=-1)\ \lor\ (b=0\land a=-1)\ \lor\ (a=b>0).
\]
Even these cases need further coefficient equalities. We allow them
without restriction in the support system. In every other case,
for each sign,
\[
 E_i\ge U_i^\pm-\mathbf1_{\operatorname{tie}(a_i^\pm,a_{i+1}^\pm)}.
 \tag{2}
\]
If an endpoint or its next coefficient survives, the diagonal is
nonzero and reciprocal. A surviving nonzero degree also occurs in
\(1-(G_i)_{11}\). If the resulting lower bound is nonpositive,
it follows from \(E_i\ge 0\).

The exact real system consists of \(H_i,L_i\ge1\), \(E_i\ge0\),
\(\sum_i x_i=H-L\), and (1)–(2) at all five indices. It has no
solution. The replay uses Boolean cases for the comparisons in
\(\max\), \(\operatorname{tie}\), and \(\operatorname{deep}\).
All remaining relations are linear with integer coefficients.
The check is unsatisfiability over the reals, so allowing real
heights and phases can only enlarge the set of Laurent candidates.

The Lean theorem `Burau4.FiveGapWidths.support_impossible` checks
(1)–(2) with integer heights and phases, which suffice because each
phase adds two exterior powers with the same fractional part modulo
one. In the theorem, `EndpointBound` is (2) with the stated
exceptions for deeper loss. The proof expands the five cyclic
indices and checks the resulting linear inequality cases. The
Laurent endpoint and matrix arguments furnishing these hypotheses
are paper deductions.

## Further exact identities

The transport and column constraints below are independent of
the final linear check.

Take the norm-two primitive negative axis of the unnormalized
product from the [half-turn analysis](fold-half-turn-trace.md).
The initial diagonal conjugation preserves its norm after extending
the variable. Transport that axis to each successive rotation by
\((K_iS)^{-1}\). If its first coordinate is \(\xi_i\), the second
is \(\xi_{i-1}\) because
\(K_iS e_2=e_1\). After a full cycle the axis changes sign.
The formula \(G_i=I-v_i v_i^*J\) gives
\((G_i)_{12}=-\xi_i\bar\xi_{i-1}\), with
\(\xi_{-1}=-\xi_4\). Hence
\[
 \prod_i (G_i)_{12}=\prod_i(1-(G_i)_{11}).
\]
The sum of the five \((1,2)\) support centers is zero.

Without any exact boundary \(x_i=-H_{i+2}\) or \(L_{i+2}\),
an endpoint cancellation in \((G_i)_{11}\) requires equal
nonzero outward excursions of the same sign at the two phase
slots. There must be at least three canceling rotations:
if two adjacent rotations have no endpoint cancellation, the
lower bound from both widest terms exceeds (1) by
\((S_i+S_{i+4})/2>0\), since each adjacent union also includes
the entire excursion of \(x_i\).
There must be a high and a low cancellation. For example,
if every low endpoint survives, summing the low degrees gives
\(\sum E_i\ge L+3H+\sum P^-_i\). Clipping the phases to their
intervals gives \(\sum P^+_i-\sum P^-_i\le 2H-L\) from
\(\sum x_i=H-L\). The sum of (1) would then bound
\(2\sum E_i\le 5H+2L+2\sum P^-_i\), a contradiction.
The upper case is dual.

With no boundary, the three canceling rotations and the two signs
force two constant-excursion runs of lengths three and two. By
cyclic rotation and high-low symmetry, take the profile
\(+,+,+,-,-\), with positive excursion \(P\) and negative
excursion \(N\). The unique low endpoints at rotations 0 and 1
give \(E_0=E_1=H+N\). At rotation 2 both endpoints are unique,
and reciprocity gives \(H-L=S_2+3P-N\). The principal minor at
rotation 1 gives \(2H+2N=S_2+S_3+S_4+P\), because the two-term
entry there has no endpoint tie. Combining yields
\(-2P=S_0+S_1+S_2+N\), impossible. This isolates the exact boundary
cases without using the solver.

One can also recover the last turn from a prefix. Put
\(X=(K_0S)(K_1S)(K_2S)(K_3S)\), \(w=Xe_1\), and \(D=1-w_2\).
The column \(w\) must be \(Ge_2\), with \(w_2\) reciprocal and
\(D(1)=1\). The unique reflection with that column is
\[
 G=I-(e_2-w)(e_2-w)^*J/D,
 \qquad K_4=X^{-1}GS .
\]
Indeed the norm of \(e_2-w\) is \(2D\), and the nonzero
\((2,2)\) entry of \(I-G\) determines its rank-one extension.
With \(\epsilon=\det X=\delta_4\), the cofactor identities give
\[
 D c_4=s^{-1}\bar X_{13}-\epsilon X_{32},\qquad
 D d_4=\bar X_{12}+\epsilon X_{33}.
\]
For the first equation, compute the third coordinate of
\(X^{-1}e_1+(X^{-1}e_2-e_1)\bar w_1/D\) and replace the
minor \(X_{11}X_{23}-X_{13}X_{21}\) by
\(-\epsilon(X^{-1})_{23}\). The second follows from the
minor \(X_{11}X_{22}-X_{12}X_{21}\).
These two Laurent divisibilities characterize integral recovery
of the fourth-indexed turn for any reciprocal \(w_2\) with
nonzero \(D\). The plane form then supplies the remaining column.

## Reproduction

```sh
lake build Proofs.FiveGapWidths
lake env leanchecker Proofs.FiveGapWidths
python3 -B notes/fold-five-reflection-gaps/check_widths.py
python3 -B notes/fold-five-reflection-gaps/check_endpoints.py
```

The first script needs either the Z3 executable or shared library.
It emits the solver-independent SMT-LIB input with `--smt2`
and requests a solver proof with `--proof`. The unsatisfiability
check is external exact arithmetic.
The second script independently audits the formulas on 5,000 exact
Laurent products and 25,000 rotations, including the upper, lower,
and equal-outside tie families and half-integral gauges.
