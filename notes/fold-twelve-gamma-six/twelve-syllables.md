# Twelve-syllable folding words with repeated heights

Take the folding basis \(a,b\) and write \(C_x=[a,b,x_1,\ldots,x_k]\)
with left-nested commutators and \([u,v]=uvu^{-1}v^{-1}\).
The quadratic filter puts integral Laurent kernel words in
\(\gamma_5(F)\), where \(F=\langle a,b\rangle\). In the degree-five
basis
\[
(C_{aaa},C_{aab},C_{aba},C_{abb},C_{bba},C_{bbb}),
\]
write the exponents as \(m_0,\ldots,m_5\). Passing the quadratic
test requires \(m_2=2m_1\) and \(m_3=2m_4\).

A cyclically reduced twelve-syllable word has the form
\[
w=a^{x_0}b^{y_0}\cdots a^{x_5}b^{y_5},
\quad p_i=\sum_{j=0}^i x_j,\quad q_i=\sum_{j=0}^{i-1}y_j .
\]
The signed exponents are nonzero. If \(w\in\gamma_5(F)\), both
exponent sums vanish and the two height lists satisfy the affine
moment equations
\(\sum_i y_i p_i^j=\sum_i x_i q_i^j=0\) for \(0\le j\le3\).
In particular, if a height list has at most four distinct values,
the exponents at each height sum to zero and each value occurs
at least twice. Since adjacent heights differ cyclically,
at most four distinct heights then means two or three.

The lower-central bound from the ten-syllable result is sharp.
With \(c=[a,b]\), the word \([c,[c,a]]\in\gamma_5(F)\)
has the cyclically reduced representative
\[
a^{-2}b^{-1}a b a b^{-1}a^{-2}b a b^{-1}a b.
\]
Its degree-five class is \(C_{aba}-C_{aab}\). It fails the
quadratic exponent relation, and its horizontal and vertical
height lists contain three and two distinct values respectively.

## Two heights

If the horizontal heights have two distinct values, they must
alternate. Translate their minimum to zero and put \(A>0\)
for their gap. Conjugating the whole word by a power of \(a\)
implements the translation. The telescoping identity
\[
w=\prod_{i=0}^{5}(a^{p_i} b a^{-p_i})^{y_i}
\]
holds for zero total horizontal displacement. Thus, after a
cyclic rotation, the word is a cyclically reduced six-syllable
word in the free subgroup
\[
H=\langle u,b\rangle,\qquad u=a^A b a^{-A}.
\]
More generally, distinct conjugates \(a^p b a^{-p}\) freely
generate, because between consecutive nonzero powers of different
conjugates their expansions have nonzero intervening \(a\)-powers.
The two \(H\) exponent sums vanish by the pure moments. Change
the free basis of \(H\) to \(h=ub^{-1},b\). The leading Lie term
of \(h\) in \(F\) has degree two and is \(A C\), where \(C=[X,Y]\)
for the degree-one signatures \(X,Y\) of \(a,b\).

Let the weight of \(h\) be two and that of \(b\) be one when
reading its image in \(F\). The basic degree-two \(H\) bracket
\([h,b]\) has initial \(F\)-degree three with term \(A[C,Y]\),
while \(H\)'s third lower central subgroup starts in \(F\)-degree
four. Thus membership in \(\gamma_5(F)\) forces \(w\in\gamma_3(H)\).
Its \(H\)-weight-three coordinate on \([[h,b],b]\) then vanishes,
because it starts in \(F\)-degree four with nonzero term
\(A[[C,Y],Y]\). The other \(H\)-weight-three coordinate, on
\([[h,b],h]\), starts at \(F\)-degree five with term
\[
A^2[[C,Y],C]=A^2(C_{abb}-C_{bba}).
\]
Here Jacobi gives
\([[C,Y],[X,Y]]=[[[C,Y],X],Y]-[[[C,Y],Y],X]\)
and the repeated mixed weight-five class is \(C_{bab}=C_{abb}\).
The image of \(\gamma_4(H)\) can only contribute a multiple of
the pure \(C_{bbb}\) class in \(F\)-degree five. Its normal
commutator generators all begin with \([h,b]\), and the only
remaining letters that keep total weight five are \(b,b\).
Conjugating these generators preserves the leading class.
Consequently \(m_3=2m_4\) on \(w\) forces the remaining
\(H\)-weight-three coordinate to vanish. Thus \(w\in\gamma_4(H)\).

A six-syllable word in the free basis \(u,b\) has three pairs.
The affine pure moments through degree two for \(\gamma_4(H)\)
force the signed exponents to sum to zero separately at each
of at most three distinct heights. Every value then repeats
at least twice, so at most one value remains, contrary to
nonzero adjacent increments. This excludes the two-horizontal-
height stratum. Swapping \(a,b\) preserves Laurent kernel
membership and gives the two-vertical-height result.

## Three heights

For three distinct horizontal heights \(P_0,P_1,P_2\), each
height occurs exactly twice with opposite vertical exponents.
Use the free subgroup on \(b_i=a^{P_i}ba^{-P_i}\) and its
antisymmetric degree-two coordinates \(k_{ij}\), defined by
the coefficient on \([b_i,b_j]\) for \(i<j\) and
\(k_{ji}=-k_{ij}\). The six-syllable word in these generators
has zero exponent sums. In this subgroup a pairwise
coordinate is zero when its two chords in the cyclic order
are disjoint or nested, and is the signed product of the
two nonzero exponents when their endpoints interlace.
This follows by setting the third generator to identity:
the induced pair word then reduces either to the identity
or to the corresponding commutator of two powers.

Use the signature \(a\mapsto\exp X,\ b\mapsto\exp Y\).
The log of the image of \(b_i\) is
\(L_i=e^{P_i\operatorname{ad}X}Y\), which has exactly one
\(Y\) in every term. Modulo all words with at least three
\(Y\)'s, the commutator of \(b_i,b_j\) is \(1+[L_i,L_j]\).
Consequently its multidegrees \((1,2)\) and \((2,2)\) are
\[
(P_i-P_j)[[X,Y],Y],\qquad
\frac{P_i^2-P_j^2}{2}[[X,[X,Y]],Y].
\]
The product of the pairwise commutators adds these
coefficients. The third lower central subgroup of the
three-generator subgroup contributes no terms of \(Y\)-degree
two. Membership in \(\gamma_5(F)\) therefore forces both
\(\sum_{i<j}k_{ij}(P_i-P_j)\) and
\(\sum_{i<j}k_{ij}(P_i^2-P_j^2)\) to vanish.
Writing \(d_i=\sum_j k_{ij}\), the antisymmetry also gives
\(\sum_i d_i=0\). Vandermonde on the three distinct \(P_i\)
gives \(d_i=0\), or \(k_{01}=k_{12}=-k_{02}\).

The three chords cannot all be noncrossing, since a
noncrossing matching on a circle has a matched pair of
adjacent vertices, contradicting nonzero horizontal steps.
Thus the common absolute coordinate is nonzero and all three
chords interlace. After reading the labels in their cyclic
first-occurrence order, the word is
\(b_i^u b_j^v b_k^z b_i^{-u} b_j^{-v} b_k^{-z}\).
In this ordering \(k_{ij}=uv,k_{ik}=uz,k_{jk}=vz\), so
the zero divergence forces \(u=z=-v\). The vertical steps
therefore alternate, giving exactly two vertical heights.
This was excluded above. The generator swap gives the same
conclusion for three vertical heights.

Thus every twelve-syllable Laurent kernel word has at least
five distinct heights on each axis.

## Necessary two-vertical-letter coefficients

Define \(W_{rs}=\sum_{i<j} y_i y_j(p_i^r p_j^s-p_i^s p_j^r)\),
with the convention \(p_i^0=1\) including at zero. In the
signature every \(Y\)-linear logarithm is \(L_i=e^{p_i\operatorname{ad}X}Y\).
The \(Y\)-degree-two part of the product log is
\(\frac12\sum_{i<j}y_i y_j[L_i,L_j]\).
This follows by expanding each exponential and subtracting
half the square of the \(Y\)-degree-one part.
Writing \(U_j=(\operatorname{ad}X)^jY\), the coefficients of
\([U_0,U_1]\) and \([U_0,U_2]\) are \(W_{01}/2\) and
\(W_{02}/4\) respectively, so \(\gamma_5(F)\) kills both.
In total degree five the relevant terms are
\[
\frac{W_{03}}{12}[U_0,U_3]+\frac{W_{12}}4[U_1,U_2]
=-\frac{W_{03}}{12}C_{aab}
+\frac{W_{12}}4(C_{aab}-C_{aba}).
\]
The quadratic constraint \(m_2=2m_1\) therefore gives
\(2W_{03}-9W_{12}=0\).
Together the three necessary equalities are
\[
W_{01}=W_{02}=2W_{03}-9W_{12}=0.
\]

## Five heights with one intervening visit

Suppose the repeated horizontal height has only one visit
between its two occurrences in one of the cyclic directions.
The chronological form is
\[
(p_0,\ldots,p_5)=(d,j,d,u,v,w).
\]
There are five distinct horizontal values. Affine changes
of horizontal coordinates preserve the necessary conditions
above. For the mixed expression, shifting each height by
\(c\) changes \(2W_{03}-9W_{12}\) by a linear combination of
\(W_{01}\) and \(W_{02}\). Each equation is homogeneous under
scaling. Normalize \(u=0,w=1,v=x\), with \(x\ne0,1\).

The aggregate vertical weights at the five distinct heights
are proportional to the barycentric weights
\[
T_i=\left(\prod_{h\ne i}(i-h)\right)^{-1}.
\]
In fact these weights annihilate the four pure moment
equations, as follows by taking leading coefficients in the
Lagrange interpolation formula for a polynomial of degree
at most three. The space of such weights is one-dimensional
by the rank of the Vandermonde matrix. As each singleton's
weight is nonzero, the common factor is nonzero.
Write the vertical steps at \(d\) as \(y_0\) and \(T_d-y_0\),
where \(T_i\) now includes the common factor.

Put \(B(t)=(t-d)(t-j)\), and write \(W(f,g)\) for the
antisymmetrized pair sum with polynomial tests \(f,g\) in
place of the two monomials. The necessary equations give
\[
R=W(1,B)=0,\qquad 2W(1,tB)-9W(t,B)=0.
\]
For the second equality, first translate the horizontal
coordinates by \(-d\). Then \(B=t(t-j+d)\), so the indicated
linear combination is \(2W_{03}-9W_{12}\) up to a multiple
of \(W_{02}\). Translating back adds only a multiple of
\(W(1,B)=0\).

For \(i=u,v,w\), write \(D_i=1/\prod_{k\in\{u,v,w\}, k\ne i}(i-k)\).
Up to the common factor already included in the \(T_i\),
\(T_i B(i)=D_i\), and  \(\sum D_i=\sum iD_i=0\).
In the following three identities, the same common factor
is omitted on each right side. In general, if the sums
of the weighted values of both \(f\) and \(g\) are zero,
\[
W(f,g)=\sum_i y_i g(p_i)\left(2\sum_{j<i} y_j f(p_j)+y_i f(p_i)\right).
\]
For \(g=B,tB\), only \(u,v,w\) contribute. The shared prefix
before \(u\) disappears by \(\sum D_i=\sum iD_i=0\).
Consequently the formulas are independent of the split
at \(d\) and reduce to
\[
\begin{aligned}
R&=-D_uT_u+(D_w-D_u)T_v+D_wT_w,\\
W(t,B)&=vR+\frac{T_u+T_w}{w-u},\\
W(1,tB)-W(t,B)&=\frac{2T_v}{w-u}.
\end{aligned}
\]
The second equation above gives \(7(T_u+T_w)=4T_v\).
Scale the vertical weights so that \(T_v=7\). This scaling
preserves all vanishing moment equations, since the vertical
heights scale with the weights. Substituting \(u=0,w=1,v=x\)
into \(R=0\) now gives
\[
T_u=18x-7,\qquad T_w=11-18x,\qquad T_d+T_j=-11.
\]
In particular, \(18x-7\) and \(18x-11\) are nonzero.

For the monic quadratic \(B(t)=(t-d)(t-j)\), the barycentric
ratios give
\[
\frac{T_u}{T_v}=\frac{(x-1)B(x)}{B(0)},\qquad
\frac{T_w}{T_v}=\frac{-xB(x)}{B(1)}.
\]
Use \(B(x)=(1-x)B(0)+xB(1)+x(x-1)\) to obtain
\[
\begin{aligned}
B(0)&=\frac{7(x-1)(18x-11)}{44},&
B(1)&=\frac{7x(18x-7)}{44},&
B(x)&=\frac{(18x-7)(18x-11)}{44},\\
d+j&=\frac{11-14x}{4}.
\end{aligned}
\]
Set \(Z=2x-1\), \(r=1-x\), \(J=x(x-1)=(Z^2-1)/4\), and
\(h=d-r\). Expanding \(B(r+h)=0\) gives
\[
h^2+A h+D=0,\quad A=3Z/4,\quad D=4J/11,\qquad
\Delta=(d-j)^2=A^2-4D=(35Z^2+64)/176.
\]

The six vertical heights are
\[
(q_0,\ldots,q_5)=(0,y_0,y_0+T_j,-11,18x-18,18x-11).
\]
Write \(H_k=\sum_i(p_i-p_{i-1})q_i^k\) with cyclic indices.
The equation \(H_1=0\) gives \(K=(j-d)T_j=11h\), which is
nonzero. The equations \(H_2=H_3=0\) give
\[
K(2y_0+T_j)=U,\quad K(3y_0^2+3y_0T_j+T_j^2)=V,
\]
where \(U=72J-121h\) and \(V=1331h-J(1674-972r)\).
These formulas follow by isolating the two terms at
\(q=y_0,y_0+T_j\) and expanding the three fixed terms. They
imply
\[
(4KV-3U^2)\Delta-K^4=0
\]
using \(K^2T_j^2=K^4/\Delta\).
By direct expansion,
\[
4KV-3U^2=-15552J^2-21384JZh+14641h^2,\qquad
\Delta h^2-h^4=3D^2+2ADh.
\]
The second identity follows from \(h^2+Ah+D=0\).
Thus the last necessary condition factors as
\[
6J(121-324\Delta)(8J+11Zh)=0.
\]
Here \(J\ne0\). If \(8J+11Zh=0\), then \(Z\ne0\), and
substituting \(h=-8J/(11Z)\) into its quadratic gives
\(16(Z^2-1)=22Z^2\), impossible over the reals.
The other factor requires \(\Delta=121/324\), so
\(Z^2=4/81\), or \(x=7/18\) or \(11/18\).
These force \(T_u=0\) or \(T_w=0\), respectively, in
contradiction to the barycentric formula.

The same argument applies after swapping the folding
generators. Therefore on any axis with five distinct
heights, the two appearances of the repeated height are
opposite in the cyclic six-position list.

## Five heights with opposite repeated visits

Translate the repeated horizontal height to zero and write
\[
(p_0,\ldots,p_5)=(0,j,k,0,u,v).
\]
Choose the vertical scale so the aggregate weights are precisely
\(T_z=1/\prod_{h\ne z}(z-h)\). Write \(\delta,T_0-\delta\) for
the two steps at zero. Define
\[
\begin{gathered}
s=j+k,\quad t=u+v,\quad p=jk,\quad q=uv,\qquad
c=s-t,\quad e=q-p,\quad a=k-j,\quad b=v-u,\quad L=2\delta-T_0,\\
A=cs+e,\quad B=ct+e,\quad
R=(cj+e)(ck+e)=(cu+e)(cv+e),\\
U=T_jT_k a=-1/(paR),\qquad V=T_uT_v b=-1/(qbR).
\end{gathered}
\]
Here \(p,q,a,b,R,U,V\) are nonzero. The two expressions for
\(R\) both equal the product of the four differences between
the two pairs of nonzero heights. For instance
\(z^2-tz+q=cz+e\) when \(z=j,k\). The analogous expression
on \(u,v\) is \(z^2-sz+p=-(cz+e)\).

Let \(A_r=T_jj^r+T_kk^r\) and \(B_r=T_uu^r+T_vv^r\), using
power zero equal to one. Then \(B_r=-A_r\) for \(1\le r\le3\).
The contributions to \(W_{0r}\) from pairs crossing the two
arcs of the cyclic list, or meeting one of the zeros, sum
to \(L A_r\). The analogous cross contributions to
\(W_{12}\) vanish. Thus
\[
\begin{aligned}
W_{01}&=U+V+LA_1,&
W_{02}&=sU+tV+LA_2,\\
W_{03}&=(s^2-p)U+(t^2-q)V+LA_3,&
W_{12}&=pU+qV .
\end{aligned}
\]
The barycentric formulas give
\(A_1=-c/R\), \(A_2=e/R\), and \(A_3=sA_2-pA_1=tA_2-qA_1\).
It follows from \(W_{01}=W_{02}=0\) that
\[
AU+BV=0,\qquad W_{03}=AU.
\]
The second equality follows by subtracting \(tW_{02}-qW_{01}\)
from \(W_{03}\).
If \(c=0\), then \(e\ne0\) because the two pairs have distinct
roots. The first relation gives \(V=-U\) and the mixed condition
then gives \(0=2eU-9(p-q)U=11eU\), a contradiction.
Scale all horizontal coordinates so \(c=1\), and normalize the
vertical scale again to the barycentric weights. Now \(A-B=1\).
Both \(A\) and \(B\) are nonzero from \(AU+BV=0\).
The mixed condition yields
\[
2AB-9pB+9qA=0,\quad
p=-A(e+2B/9),\quad q=-B(e+2A/9),\quad R=-2AB/9.
\]
The last formula uses \(R=p+es+e^2=p+eA\).

We also have the opposite-axis pure moment \(H_3=0\).
To apply it, view each arc as two vertical steps, with heights
from its initial vertex to its final vertex. Its center is the
average of its initial and final height. The difference of the
centers, first arc minus second, is \(L/2\). Translating the whole
vertical path by the second center preserves \(H_3=0\) because
the lower moments also vanish. Discrete integration by parts
writes \(-H_3\) as
\(\sum_i p_i(q_{i+1}^3-q_i^3)\). The contributions at the two
visits to horizontal zero vanish. In the first arc's centered
coordinates, the three values of the vertical path are
\(-A_0/2,(T_j-T_k)/2,A_0/2\). Consequently the first, second and
third increments weighted by the horizontal heights are
\[
A_1,\qquad U,\qquad A_1 A_0^2/4+U(T_j-T_k)/2
\]
respectively. For the second arc use \(B_1=-A_1\) and
replace \(A_0,U,T_j-T_k\) by \(B_0,V,T_u-T_v\).
Translating back by the difference of centers adds
\(3LU/2+3L^2 A_1/4\) to the first arc's cubic increment.
Using \(U+V+L A_1=0\) gives the equivalent relation
\[
A_1^2(A_0^2-B_0^2)+2A_1[U(T_j-T_k)+V(T_u-T_v)]
-3(U^2-V^2)=0.
\]
The necessary barycentric differences and sums are
\[
A_0=-A/(pR),\quad B_0=B/(qR),\quad
T_j-T_k=U(sA-2p),\quad T_u-T_v=V(-tB+2q).
\]
Multiplying the cubic equation by \(R^2/U^2\) and using
\(V/U=-A/B\), \(U=-1/(paR)\) and \(V=-1/(qbR)\) gives
\[
A^2(a^2-b^2)-2R\left[(sA-2p)+\frac{A^2}{B^2}(-tB+2q)\right]
-3R^2\left(1-\frac{A^2}{B^2}\right)=0.
\]

Define \(Z=2A-1=A+B\) and \(M=A+e-1/2\). From the formulas
for \(p,q\) and \(s,t\),
\[
a^2=(M+1/2)^2+\frac{2}{9}(Z^2-1),\qquad
b^2=(M-1/2)^2+\frac{2}{9}(Z^2-1).
\]
The bracketed expression in the cubic relation simplifies to
\((A/B)(-M+Z/18)\). Using \(R=-2AB/9\), the full relation is
\((14A^2/81)(9M+Z)=0\), so \(M=-Z/9\).
On the other hand \(V/U=pa/(qb)=-A/B\) implies
\[
(N-1/9)^2 a^2 - (N+1/9)^2 b^2=0,
\qquad N=M-7Z/18.
\]
Indeed \(e+2B/9=N-1/9\) and \(e+2A/9=N+1/9\).
Substituting \(M=-Z/9\) gives \(5Z(1-Z^2)/1458=0\).
The values \(Z=\pm1\) would put \(A\) or \(B\) equal to zero.
Therefore \(Z=0\). We obtain \(e=0\), \(p=q=1/18\) and
\(s=1/2,t=-1/2\). The two pairs are
\[
\{j,k\}=\{1/6,1/3\},\qquad \{u,v\}=\{-1/3,-1/6\}.
\]
The unsquared equation \(V/U=-A/B=1\) now gives \(a=b\).
This leaves just the two common orientations of the pairs.

For the increasing orientation the exact horizontal and vertical
steps are
\[
x=(1,1,1,-2,-2,1)/6,\qquad
y=(54,-216,54,270,54,-216).
\]
For the decreasing orientation they are
\[
x=(2,2,-1,-1,-1,-1)/6,\qquad
y=(270,54,-216,54,-216,54).
\]
Both follow from the barycentric formulas and
\(2\delta-T_0=-(U+V)/A_1\).
With \(V_{rs}=\sum_{i<l}x_i x_l(q_i^r q_l^s-q_i^s q_l^r)\),
both give \((V_{03},V_{12})=(-577368,-157464)\).
The swapped quadratic relation requires
\(2V_{03}-9V_{12}=0\), but the value here is \(262440\).
This excludes both candidates.

Combining both placements of the repeated height and the
two- and three-height exclusions shows that **a twelve-syllable
integral kernel word must have six distinct heights on each
axis**. The proof uses the quadratic kernel containment and
degree-five projection, along with exact arithmetic on two
normalized pairs of step profiles. The six-distinct-heights
stratum remains open in this analysis.
