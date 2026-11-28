# Excluding four odd gaps in a reflection word

Work with the three involutions \(S,U,T\), with \(a=US\) and
\(b=ST\) in the even free subgroup. In the [integral folding
frame](fold-hnn-orbit.md), write
\[
 z=-t,\quad s=t+t^{-1},\quad p=s-1,\quad q=1-t,\quad D=sq\bar q=1-p^2,
 \qquad
 A=\operatorname{diag}(z^{-1},z,1),\quad
 T=\begin{pmatrix}1&0&0\\0&p&s\bar q\\0&q&-p\end{pmatrix}.
\]
The bar inverts \(t\), and \(S\) swaps the first two coordinates.
These matrices preserve \(J=\operatorname{diag}(1,1,s)\).
The group \(K=\langle a,T\rangle\) is \(\mathbb Z*C_2\), and its even
subgroup is free on \(a,c\), where \(c=T a^{-1}T\).
Every \(K\)-matrix is block diagonal on the first line and the last
two coordinates. Write \(\chi_i=z^{\ell_i}\) for the first-line
character of \(K_i\) and \(c_i,d_i\) for its \((3,2),(2,2)\) entries.

Cut a cyclic word at the odd gaps between successive appearances
of \(T\). Every such gap is an \(a\)-power followed by \(S\).
The intervening \(T\)'s are separated by nonzero \(a\)-powers.
The cyclic word therefore has the form
\[
 G=K_1S\cdots K_nS,\qquad K_i\in K\setminus\langle a\rangle .
\]
Nielsen kernel invariance allows any color to serve as \(T\).

The plane stabilizer of either coordinate line \(e_2,e_3\) in \(K\)
is \(\langle a\rangle\). For the even part, take slope \(r=x_3/x_2\)
and the valuation at \(t^{-1}=0\). The two \(a\)-domains have
positive and negative valuation, including zero and infinity.
The two \(c\)-domains are their images under \(T\) and have
valuation zero with leading coefficient \(-1\), by
\(r\mapsto(q-pr)/(p+s\bar q r)\). These four domains give ping-pong.
After removing exterior \(a\)-powers, a reduced word containing \(c\)
sends either coordinate slope into a \(c\)-domain. If \(hT\) fixed a
coordinate line, \(hch^{-1}\) would fix it, since \(c\) fixes the
\(T\)-image of each \(a\) coordinate line. This contradicts its
abelianization in the even subgroup. In particular both plane
off-diagonal entries of each displayed arc are nonzero.

## The even-gap normalization

Suppose the odd product \(G\) is an involution. Its determinant is
\(-1\), and at \(t=-1\) it fixes \((1,1,-1)^{\mathsf T}\).
It follows that its trace is one and \(M=I-G\) has rank one over
\(\mathbb Q(t)\). Also \(JG=G^*J\).

At \(t=1\), \(A=\operatorname{diag}(-1,-1,1)\) and
\(T=\operatorname{diag}(1,1,-1)\). Every \(K_i(1)\) is diagonal
with equal first two entries. If \(n\) is even, the product of
swaps on those entries is identity. Trace one and determinant
minus one therefore give \(G(1)=\operatorname{diag}(1,1,-1)\).
The minors \(M_{ii}M_{33}=M_{i3}M_{3i}\) for \(i=1,2\) imply
that both \(M_{ii}\) vanish to order at least two at \(1\).

The logarithmic derivatives of \(\chi_i\) and \(d_i\) at \(1\)
are \(\ell_i\) and \(-\ell_i\). For \(d_i\), the result follows
by the product rule because every factor of a \(K\)-word is
diagonal at \(1\), the plane contribution of \(A^{\pm1}\) is
\(\pm1\), and \(p'(1)=0\). To first order the \((1,1)\) entry
of \(G\) is the product of the odd-indexed \(\chi_i\) and
even-indexed \(d_i\). A path through the third coordinate
would use two off-block entries vanishing at \(1\).
The diagonal entry \(G_{11}\) is self-reciprocal, so its
derivative vanishes at \(1\). This gives
\[
 \ell_1-\ell_2+\cdots+\ell_{n-1}-\ell_n=0.
\]
Hence the cyclic equations \(v_i+v_{i+1}=\ell_i\) have integral
solutions, obtained by setting \(v_1=0\) and using the recurrence.
The substitutions
\(K_i S\mapsto A^{v_i}K_i S A^{-v_{i+1}}\) conjugate the product
and set every first-line character to 1. This applies to all
even \(n\).

## Necessary cancellations at the two Laurent endpoints

Work after the even-gap normalization. In the free product \(K\)
write the \(i\)-th arc as
\[
 A^{m_{i,0}}T A^{m_{i,1}}T\cdots T A^{m_{i,r_i}}.
\]
Here \(r_i\ge1\), the interior powers are nonzero, and the sum of
all powers is zero because the first-line character is 1. Set
\[
 P_i=\sum_{0<j<r_i}\max(m_{i,j},0),\quad
 N_i=\sum_{0<j<r_i}\min(m_{i,j},0),\quad
 H_i=r_i-N_i,\quad L_i=r_i+P_i,\quad C_i=H_i+L_i-1.
\]
The highest and lowest exponents of \(d_i\) are \(H_i,-L_i\),
and those of \(c_i\) are \(H_i-m_{i,0},-L_i-m_{i,0}+1\).
To see this, expand the plane product by its intermediate
coordinate choices. At the highest degree all four entries of
\(T\) have degree one. Each interior power selects its unique
maximizing coordinate. At the lowest degree the four exponents
are \(-1+\text{row}-\text{column}\), with indices \(0,1\) on
the plane. The row and column increments telescope, and again
each interior power has a unique minimizing coordinate.
Thus \(C_i\) is the span of \(c_i\).

For the product starting at the \(i\)-th turn, let \(G_i=K_i S
K_{i+1}S K_{i+2}S K_{i+3}S\), with indices read modulo four.
With \(\delta_j=\det K_j\in\{1,-1\}\),
\[
 (G_i)_{11}=d_{i+1}d_{i+3}
   -s\delta_{i+1}\delta_{i+2}\bar c_{i+1}\bar d_{i+2}c_{i+3},
 \qquad (G_i)_{12}=-s\delta_{i+1}\bar c_{i+1}c_{i+2}.
\]
Put \(m=m_{i+1,r_{i+1}}+m_{i+3,0}\).
The second term in \((G_i)_{11}\) extends farther than the first
at the high end by \(L_{i+2}-m\), and at the low end by
\(H_{i+2}+m\). At least one difference is positive.
Here cancellation means loss of a global endpoint of the union
of the two support intervals. It can occur only at the respective tie
\(m=L_{i+2}\) or \(m=-H_{i+2}\).

The coefficient signs also determine whether a tie cancels.
Write \(n_i^+\) and \(n_i^-\) for the numbers of positive and
negative interior powers of \(K_i\). For \(d_i\), the high and
low coefficient signs are \((-1)^{n_i^- - N_i}\) and
\((-1)^{n_i^+ - P_i}\). This follows from the two unique paths
above, since the highest coefficients of \(T\) have row signs
\((+,-)\) and the lowest have column signs \((+,-)\).
Changing from \(d_i\) to \(c_i\) multiplies these signs by
\(-(-1)^{m_{i,0}}\) and \(+(-1)^{m_{i,0}}\), respectively.
Inserting these signs in the two terms of \((G_i)_{11}\)
gives sign ratio \((-1)^{n_{i+2}^+-1}\) at the high tie and
\((-1)^{n_{i+2}^--1}\) at the low tie. The endpoint cancels
exactly when the corresponding count is even.

Assume \(G\) is an involution. Its cyclic rotations are
self-adjoint, and \((G_i)_{22}=(G_{i-1})_{11}\) because
\(K_{i-1}S\) sends \(e_2\) to \(e_1\) in this gauge.
Rank one gives
\[
 (1-(G_i)_{11})(1-(G_{i-1})_{11})
 =N((G_i)_{12})=s^2N(c_{i+1})N(c_{i+2}).
\]
Put \(E_i=\deg(1-(G_i)_{11})\). The preceding identity gives
\(E_i+E_{i-1}=2+C_{i+1}+C_{i+2}\). If neither endpoint cancels
in the \(i\)-th rotation, the span of \((G_i)_{11}\) is at
least the span of its second term. Self-reciprocity gives
\[
 2E_i\ \ge\ 3+C_{i+1}+C_{i+2}+C_{i+3}.
\]
Applying both inequalities to two consecutive rotations would give
\(4+2C_{i+1}+2C_{i+2}\ge
6+C_i+2C_{i+1}+2C_{i+2}+C_{i+3}\), impossible.
Thus hypothetical involutions at four gaps require actual endpoint
cancellations in at least two opposite rotations, with the
ties and coefficient parities above.

## Opposite rank-one identities

For each rotation choose a negative eigenvector \(v_i=(x_i,y_i,z_i)^{\mathsf T}\).
Starting with one \(v_i\), take \(v_{i+1}=(K_iS)^{-1}v_i\); hence
\(v_{i+4}=-v_i\). Since the turns preserve the form, a single
reciprocal scalar \(\lambda=2/(v_i^*Jv_i)\) gives
\(I-G_i=\lambda v_i v_i^*J\) in every rotation. The denominator is
nonzero by anisotropy of the form, or by orthogonality of the two
eigenspaces of the involution. The first coordinate in
\(K_i S v_{i+1}=v_i\) says \(y_i=x_{i-1}\).
The nonzero entry \((G_i)_{12}\) makes every \(x_i\) nonzero.

Set \(w_i=x_i/c_{i+2}\) in \(\mathbb Q(t)\), with
\(w_{i+4}=-w_i\). The \((1,2)\) entry gives
\[
 \lambda w_i\bar w_{i-1}=s\delta_{i+1}.
\]
Comparing with the reciprocal of the previous equation and using
the sign after four shifts gives
\(w_{i+2}=-\delta_i\delta_{i+1}w_i\). In particular
\[
 E_i-E_{i+2}=C_{i+2}-C_i. \tag{1}
\]
Indeed, \(1-(G_i)_{11}=\lambda N(x_i)\), and the ratio of these
diagonal differences at \(i,i+2\) is
\(N(c_{i+2})/N(c_i)\).

Put \(u=(SK_{i+1}S)e_1=(d_{i+1},0,c_{i+1})^{\mathsf T}\) and
\(u'=(SK_{i+3}S)^{-1}e_1\). Then \(G_i u'=K_i u\).
The first two coordinates of \((I-G_i)u'\) are
\[
 F_i=\bar d_{i+3}-d_{i+1},\qquad s\delta_i\bar c_i c_{i+1}.
\]
The first formula uses preservation of the plane form to
compute the first coordinate of \(u'\). Dividing these
coordinates along the rank-one image gives
\[
 F_i=s\delta_i\,\frac{x_i}{x_{i-1}}\bar c_i c_{i+1}
     =\lambda\delta_i\delta_{i+1}N(w_i)\bar c_i c_{i+2}
     =-\lambda x_i\bar x_{i+2}.
\]
Both \(F_i\) and the two diagonal differences are nonzero.
Taking norms and highest degrees gives
\[
 \operatorname{span}(F_i)=E_i+E_{i+2}. \tag{2}
\]
Each \(E_i\) is strictly positive. The Laurent polynomial
\(1-(G_i)_{11}\) is reciprocal and nonzero, and it
vanishes at \(t=1\), so it cannot have degree zero.

## Centers of the opposite diagonal products

Write \(P=d_{i+1}d_{i+3}\), and let \(Q\) be the second term
in \((G_i)_{11}\). Let \(a\) be the center of the support
interval of \(P\), and put
\(W=\operatorname{span}(Q)=C_{i+1}+C_{i+2}+C_{i+3}+3\).
The width difference \(W-\operatorname{span}(P)\) is \(C_{i+2}+1\).

Suppose \(2|a|\le C_{i+2}+1\). Then the support of \(P\)
lies in \([-W/2,W/2]\). The interval of \(Q\) must be centered
at zero. Otherwise one endpoint is strictly outside
\([-W/2,W/2]\) and has no opposite endpoint in \(P+Q\).
That would contradict reciprocity. Since \(P\) is narrower
than \(Q\), it can meet at most one of its endpoints, and
reciprocity prevents cancellation at only one. Both endpoints
of \(Q\) therefore survive, giving \(2E_i=W\).

In \(F_i\) the two intervals have widths \(C_{i+3}+1,C_{i+1}+1\)
and their centers differ by \(|a|\). Their union has width
at most the maximum of those two numbers and
\[
 \tfrac12(C_{i+3}+C_{i+1}+2)+|a|\le W/2 .
\]
By (1) and (2) the actual width of \(F_i\) is
\[
 E_i+E_{i+2}=W-C_{i+2}+C_i=C_{i+1}+C_{i+3}+C_i+3 .
\]
It is larger than \(C_{i+3}+1,C_{i+1}+1\),
and also larger than \(W/2=E_i\) since \(E_{i+2}>0\).
This contradiction proves
\[
 2|\operatorname{center}(d_{i+1}d_{i+3})|>
 \max(C_{i+2},C_i)+1, \tag{3}
\]
where the maximum follows by applying the same argument
after rotation by two.

We also need the endpoint rule for \(P+Q\) when
\(2|a|>W-\operatorname{span}(P)\). If \(a>0\), the upper
endpoint \(h\) of \(P\) satisfies \(h>W/2\). The upper
endpoint of \(Q\) cannot be greater than \(h\):
it would survive in the sum, but the opposite exponent
would be below the support of both terms. If that endpoint
equals \(h\), it must cancel, since both lower endpoints
are strictly above \(-h\). Here the lower endpoint of \(Q\)
is strictly below that of \(P\) and survives. If the upper
endpoint of \(Q\) is below \(h\), the upper one of \(P\)
survives and reciprocity forces the lower endpoint of
\(Q\) to equal \(-h\). There is no cancellation at either
end and \(E_i=h\). For \(a<0\) the same rule holds with
upper and lower exchanged. Thus, for a fixed opposite
pair of rotations, if they both cancel then they cancel
at the same end.

## The four-gap contradiction

By the earlier width comparison two opposite rotations
must cancel. Renumber to make them rotations 1 and 3.
Write \(H_A=H_1+H_3\), \(L_A=L_1+L_3\),
\(H_B=H_2+H_4\), and \(L_B=L_2+L_4\).
If the cancellations are at the high end, adding
the two tie equations gives
\[
 H_B-L_B=L_A .
\]
In fact the sum of the outer powers on the left of the
tie equations is
\((m_{2,0}+m_{2,r_2})+(m_{4,0}+m_{4,r_4})=H_B-L_B\).
By (3), \(L_A>\max(H_1+L_1,H_3+L_3)\), so
\(L_3>H_1\) and \(L_1>H_3\). The two far endpoints in
\(\bar d_1-d_3\) are therefore \(-L_3,L_1\) and both survive.
Equation (2) gives \(E_2+E_4=L_A\).

The common opposite diagonal product \(d_1d_3\) for rotations
2 and 4 has negative center because \(H_A<L_A\).
If either rotation had no cancellation, the endpoint
rule would give \(E_2=L_A\) or \(E_4=L_A\), impossible
because both are strictly positive and sum to \(L_A\).
So both rotations cancel at the low end. Adding those
tie equations gives
\[
 H_A-L_A=-H_B.
\]
Together the two equations imply \(H_A=-L_B<0\), a contradiction.

If rotations 1 and 3 first cancel at the low end, their
tie equations give \(H_B-L_B=-H_A\).
The center inequality implies \(H_3>L_1\) and \(H_1>L_3\).
Then \(\bar d_1-d_3\) has span \(H_A\) and \(E_2+E_4=H_A\).
The positive center of \(d_1d_3\) now forces upper
cancellation in both remaining rotations, giving
\(H_A-L_A=L_B\). The two equations yield \(L_A=-H_B<0\).
This excludes every odd reflection involution with
four odd gaps around one color, with arbitrary arc lengths.

## A separate first-order test for inverse opposite arcs

At four gaps the \((1,2)\) entry is a nonzero unit times
\(s\bar c_2c_3\), by multiplying the four block matrices.
Thus \(M\) has nonzero first row. For such a rank-one matrix,
a vector in its image with zero first coordinate is zero.

Suppose the second and fourth arcs lie in inverse
\(\langle a\rangle\) double cosets. Absorbing their exterior
\(a\)-powers into the neighboring arcs and using
\(SA^m=A^{-m}S\), write \(G=H R L R^{-1}\) with \(R=SPS\).
Here \(H,L,P\in K\setminus\langle a\rangle\); membership is
preserved when multiplying on either side by \(a\)-powers.
The vector \(u=R e_1=(d_P,0,c_P)^{\mathsf T}\) is an eigenvector
of \(RLR^{-1}\) with character \(\chi_L\). The first coordinate
of \(Mu\) is \((1-\chi_H\chi_L)d_P\).
It equals \(M_{11}d_P+M_{13}c_P\), which vanishes to order at
least two at \(1\) by the diagonal minor and \(c_P(1)=0\).
Since \(d_P(1)\) is a unit, the Laurent monomial \(\chi_H\chi_L\)
is identically 1. Indeed, if \(z^m-1\) vanishes at \(1\) for
\(m\ne0\), its derivative there is \(m\).
The nonzero first row then gives \(Mu=0\), so
\(H u=\chi_L^{-1}u\). This would make \(H\) preserve the line
of \(e_3\) in the last two coordinates, contrary to its
plane stabilizer.

There is also a restriction on any four arcs after the
even-gap normalization. Put \(u=(SK_2S)e_1\) and
\(u'=(SK_4S)^{-1}e_1\). Both lie in the \(e_1,e_3\) plane and
\(G u'=K_1 u\). The first coordinate of \(M u'\) is
\(\bar d_4-d_2\). If these diagonal entries agree, the nonzero
first row implies \(u'=K_1 u\). This is impossible because
the second coordinate of \(K_1 u\) is \((K_1)_{23}c_2\ne0\).
In particular opposite gauged diagonal entries cannot be
reciprocal conjugates.

## Verification

The [Lean jet lemma](../Proofs/FourthTurnJet.lean) proves the
vanishing of the first diagonal jet from the rank-one minors
and the signed character and vector conclusions used for
opposite arcs. The even-gap normalization and complete four-gap exclusion
are paper deductions. The endpoint calibration independently
multiplies 1,440 rotated products, including forced high and low ties.

```sh
python3 -B notes/fold-four-reflection-gaps/check_extrema.py
lake build Proofs.FourthTurnJet
lake env leanchecker Proofs.FourthTurnJet
```
