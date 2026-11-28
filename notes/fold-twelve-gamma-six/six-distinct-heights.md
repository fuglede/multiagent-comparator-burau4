# Twelve syllables with six distinct heights

Use the coordinates \(p_i,q_i,x_i,y_i\) and the necessary
mixed relations from [the repeated-height analysis](twelve-syllables.md).
Here all six horizontal heights are distinct. The four pure
equations through horizontal degree three give
\[
y_i=\frac{\alpha+\beta p_i}{\prod_{j\ne i}(p_i-p_j)}.
\]
Both numerator choices satisfy the equations by Lagrange
interpolation, and they span the solution space by Vandermonde
rank. The pair \((\alpha,\beta)\ne(0,0)\) and no numerator is zero.

## Rank determinant

Write the six sorted values as \(P_0<\cdots<P_5\) and let
\(Q=\prod_{i<j}(P_j-P_i)\). The necessary conditions
\(W_{01},W_{02},2W_{03}-9W_{12}=0\) are three homogeneous
binary quadratics in \((\alpha,\beta)\). Their coefficient
matrix has rows ordered as above and columns
\(\alpha^2,\alpha\beta,\beta^2\).
For a chronological pair with sorted ranks \(i<j\), its
contribution after clearing denominators with \(Q\) is
\[
(-1)^{i+j}\operatorname{Vand}(\{P_k:k\notin\{i,j\}\})
\begin{pmatrix}1\\P_i+P_j\\2P_i^2-7P_iP_j+2P_j^2\end{pmatrix}
\begin{pmatrix}1&P_i+P_j&P_iP_j\end{pmatrix}.
\]
Reverse the sign for a pair appearing in the other order.
The determinant must vanish.

Cyclic rotation, reversing the chronology, and reflecting
the horizontal values preserve whether the equations vanish.
Cyclic rotation uses the fact that both weighted test sums
in each pair sum are zero. Reversing chronology negates each
sum. Reflection is the affine coordinate change discussed in
the repeated-height analysis. Rank orders can therefore be
represented by the lexicographic minima of these orbits,
starting with rank zero. There are 38. The exact polynomial
replay divides only by positive differences \(P_j-P_i\).
Nine determinants then have coefficients of one strict sign,
giving the exclusions
\[
012345,\ 013245,\ 014235,\ 024135,\ 025134,\
025143,\ 034125,\ 034215,\ 043215.
\]
For order \(032514\), call the five successive gaps
\(a,b,c,d,e\). The only negative terms in the stripped
determinant occur in the two groups
\[
b(8a^2-14ae+14e^2),\qquad d(14a^2-14ae+8e^2).
\]
The bracketed polynomials are
\(8(a-e)^2+2ae+6e^2\) and
\(8(a-e)^2+2ae+6a^2\), so both are positive. All remaining
coefficients are nonnegative. This gives a tenth exclusion.

For every other order, the determinant takes opposite
signs on positive integral gap profiles. The profiles
are found and verified by exact evaluation. Continuity
gives a positive real zero for each such order, though
a determinant zero alone need not allow a null vector
of the form \((\alpha^2,\alpha\beta,\beta^2)\).

A further test asks whether the first two binary quadratics
have a common homogeneous root. If their coefficient rows
are \((a,b,c)\), \((d,e,f)\), their resultant is
\[
(af-cd)^2-(ae-bd)(bf-ce).
\]
A common root forces this to vanish, by the quadratic
Sylvester determinant. Divide out only positive differences,
first from each full row and then from the resultant. The
result has a strict coefficient sign in four more orders,
\(012534,012543,021435,031425\). The two tests therefore
exclude 14 of the 38 rank orders.

## An infinite family surviving the signature conditions

Take positive horizontal gaps \((A,B,2A,B,A)\), order
\(013542\), and the vertical weights with constant
nonzero numerator. In terms of positive \(s,v\), the steps
are
\[
x=(-A-B,A,2A+B,A+B,-A,-2A-B),\qquad
y=(-s,v,s+v,s,-v,-s-v),\quad \frac{v}{s}=\frac{3A+B}{B}.
\]
For example \(A=B=s=1,v=4\) gives a genuine integral cyclic
word with all six heights distinct on both axes. For every
integral choice of the displayed ratios, the word belongs
to the sixth lower central subgroup.

To verify this, scale the vertical weights so \(s=B\), and
write \(D=A+B\), \(C=2A+B\), \(V=3A+B\), \(T=3A+2B\).
The first and second triples of each centered height list
are negatives. The first triples are
\((-C,-D,A)\) horizontally and \((-V,-T,-B)\) vertically.
The weighted even pure moments vanish by the opposite
steps. The horizontal odd moments through degree three
are zero by the barycentric formula. For the vertical
odd moments use \(DV-AT-CB=DV^3-AT^3-CB^3=0\).
The degree-four mixed relation follows from \(W_{02}=0\).
The cross contribution between the two halves of the
pair sum vanishes, and the contribution of each half is
\[
(-BV)(D^2-C^2)+(-BT)(A^2-C^2)+VT(A^2-D^2)
=BVT(A+D-C)=0.
\]
Thus the pure terms and the sole mixed degree-four
coordinate vanish, so the word lies in \(\gamma_5\) by the
free Lie basis through degree four. Simultaneously invert
the two generators by the automorphism \(\iota\).
The word has the form \(h\iota(h)\), so \(\iota\) conjugates it
by \(h\). On the fifth associated graded piece, \(\iota\)
acts by negation, while conjugation fixes the class.
The fifth piece is torsion-free and this class vanishes.
This shows that the existing projection criteria on
\(\gamma_5/\gamma_6\) cannot rule out twelve syllables.

## Laurent trace exclusion of the half-turn family

The entire displayed family is detected by the representation,
even when the ratio condition is dropped and only
\(A,B,s,v\in\mathbb Z_{>0}\), \(v>s\), are retained.

Use the column eigenbasis
\[
S=\begin{pmatrix}1&1&0\\0&1+t&0\\0&t&1\end{pmatrix}
\]
for the folding matrix of \(a\). The eigenvalues in order
are \((-t^{-1},1,-t)\). For \(b\) use \(G=\rho(\sigma_2)S\)
with the same ordered eigenvalues. Direct multiplication
gives
\[
C=S^{-1}G=\frac1{1+t}
\begin{pmatrix}1&1+t^2&-1\\t&t-t^2&1\\-t^2&t+t^3&1\end{pmatrix},
\qquad
D=G^{-1}S=\frac1{1+t}
\begin{pmatrix}t&t+t^{-1}&-t^{-1}\\1&1-t^{-1}&t^{-1}\\-t&1+t^2&t\end{pmatrix}.
\]
Let \(L(n)=\operatorname{diag}((-t^{-1})^n,1,(-t)^n)\).
Expand the trace in alternating eigenbases and combine
the two short transitions as the full rational matrices
\[
C L(-s)D L(A)C,\qquad C L(s)D L(-A)C.
\]
This collects cancellations internal to the omitted
four diagonal factors. The remaining eight exponents
in order are
\[
(-A-B,v,2A+B,s+v,A+B,-v,-2A-B,-s-v).
\]
The eight transition matrices are the first combined
transition, \(D,C,D\), the second combined transition,
and \(D,C,D\). In each of the \(3^8\) scalar terms, add
the highest degrees of the eight transition entries and
the eight eigenvalue powers. A zero transition entry
makes the whole term zero. The exact certificate verifies
the unique maximum uses modes \((-1,1,1,1,1,-1,-1,-1)\)
in the ordered eigenbases and that its degree is positive.
Hence the summed trace is nonconstant.

It suffices to take \(B=1,v=s+1\) in all comparisons.
Increasing \(B\) or \(v\) only increases some of the eight
absolute exponents. The winning term already uses the
growth mode at every one. Its degree stays positive and
the winning margins cannot decrease.

The exact replay covers the remaining unbounded
\((A,s)\)-domain as follows. The numerator coefficients
in the combined transitions are sums over the two eliminated
modes with shifts \(k s+\ell A\), \(k,\ell\in\{-1,0,1\}\),
and with unshifted Laurent support in \([-1,8]\).
When \(A,s\ge10\), the term attaining both maximal
shifts is separated above every other mode at its leading
degree. It is nonzero in every entry, so the degrees of
all entries are affine functions of \((A,s)\) there.
When \(A\ge28\) and \(s\le9\) is fixed, group by \(\ell\).
The supports of groups of different \(\ell\) are disjoint
because each has width at most \(9+2s\le27\). Each
group either vanishes identically or has an affine
highest degree determined by \(\ell\) and its fixed
coefficients. The same applies with \(A,s\) interchanged.
The replay checks the margins and their slopes by taking
neighboring integer arguments on each affine ray, and both
coordinate rays in the region where both are at least ten.
It checks all remaining pairs individually. This establishes
the trace exclusion without imposing an exponent bound.

## Excluding every centrally symmetric height list

Suppose the horizontal heights satisfy \(p_{i+3}+p_i=c\)
for all \(i\) modulo six. Translate them by \(-c/2\).
In chronological order they become
\((r_0,r_1,r_2,-r_0,-r_1,-r_2)\), where the \(r_i\) are
nonzero and have distinct squares. Put \(\tau_i=1/\Delta(r_i)\)
with \(\Delta(r)=\prod_{p_j\ne r}(r-p_j)\). The two triples
of vertical weights are \((\alpha+\beta r_i)\tau_i\) and
\((-\alpha+\beta r_i)\tau_i\).
The pure moments give \(\sum_i r_i\tau_i=0\) on the first
triple, so the cross contribution of the two triples
to \(W_{01}\) is zero. The contributions internal to the
triples cancel in the \(\alpha^2\) and \(\beta^2\) coefficients.
The remaining coefficient gives
\[
 W_{01}=2\alpha\beta S,\qquad
 S=\sum_{i<j<3}\tau_i\tau_j(r_j^2-r_i^2).
\]
For \(W_{02}\), a rotation by three negates \(\alpha\)
without changing the pair sum, so its mixed coefficient
vanishes. For each of the two pure coefficients, the
weighted test sums of both triples are equal or both
negative, so cross contributions vanish. This gives
\[
 W_{02}=2(\alpha^2 S+\beta^2 S'),\qquad
 S'=\sum_{i<j<3}r_i r_j\tau_i\tau_j(r_j^2-r_i^2).
\]
If \(E=\prod_{0\le i<j<3}(r_j^2-r_i^2)\), use
\(\tau_i^{-1}=2r_i\prod_{k\ne i}(r_i^2-r_k^2)\) to obtain
\[
 S=\frac{-r_2+r_1-r_0}{4r_0r_1r_2 E},\qquad
 S'=-\frac1{4E}.
\]
If \(S\ne0\), then \(\alpha\beta=0\) and neither pure
square can vanish. Thus \(S=0\), \(\beta=0\), and \(r_1=r_0+r_2\).

Rotate so \(r_0\) is the negative value of largest absolute
magnitude. The relation then gives \(r_0=-(M+N)\), \(r_1=-M\),
\(r_2=N\) with \(M,N>0\) and \(M\ne N\).
Reversing the height chronology interchanges \(M,N\).
At the word level this reversal is word inversion followed by
inversion of the generator \(b\), both preserving the kernel
test. We may assume \(M>N\). The relation also ensures these
centered heights are integers, since \(r_2=r_1-r_0\) and
\(-r_0=r_2-r_1\) are consecutive steps.
Choose \(A=N,B=M-N\). By inverting \(b\) if necessary,
the three first-half vertical steps from the constant barycentric
numerator are \((-s,v,s+v)\) with \(v/s=(3A+B)/B>1\).
The grouped trace exclusion applies. The same result on the
other axis follows by swapping generators.

Thus both height lists of any twelve-syllable integral kernel
word must be noncentrally symmetric as well as having six
distinct values.

## Reproduction

Run `python3 check-five-height-identities.py` for the companion
repeated-height arithmetic and `python3 half-turn-collapsed.py`
for the uniform trace certificate. Compile
`six-rank-certificates.cpp` with `g++ -O2 -std=c++20` to replay the
14 exact rank exclusions. `python3 test-six-ranks.py` prints
opposite-sign witnesses on all 28 other rank orders.
These scripts use exact integer or rational arithmetic.
The general twelve-syllable case with nonzero degree-five
class remains open.
