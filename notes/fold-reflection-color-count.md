# A color-count obstruction for odd reflection words

Let \(F=\langle a,b\rangle\) be the folding group. Extend it by the involution \(S\) which conjugates \(a,b\) to their inverses. With \(U=aS\) and \(T=Sb\) this extension is
\[
\Gamma=\langle S,U,T\mid S^2=U^2=T^2=1\rangle.
\]
Its even subgroup is \(F\), with generators \(a=US\) and \(b=ST\). We prove that the image of a cyclically reduced odd word of length greater than one cannot square to the identity if any color occurs at most seven times. The length between occurrences of a color is unrestricted. A larger sufficient condition uses the parity of those gaps.

See the [Lean proof by meeting columns and two jets](fold-turn-mass.md)
for an independent derivation of the exclusion through seven occurrences.

## Matrices and parity

Use the integral frame \((e_1,te_3,(1,1+t,t)^{\mathsf T})\) and form \(J=\operatorname{diag}(1,1,s)\) of the [integral folding representation](fold-hnn-orbit.md). Set \(s=t+t^{-1}\), \(p=s-1\), \(q=1-t\), and \(\bar q=1-t^{-1}\). In this frame \(S\) swaps the first two coordinates, and
\[
 A=\operatorname{diag}(-t^{-1},-t,1),\qquad
 T=\begin{pmatrix}1&0&0\\0&p&s\bar q\\0&q&-p\end{pmatrix},
 \qquad U=AS .
\]
Here \(A\) is the image of \(a\), and \(ST\) is the image of \(b\). The identity \(p^2+s q\bar q=1\) verifies the reflection and isometry equations for \(T\). Each reflection has determinant \(-1\).

For an odd matrix \(G\), \(G^2=I\) implies trace one. Indeed, at \(t=-1\) both \(S\) and \(T\) fix \((1,1,-1)^{\mathsf T}\), and \(U(-1)=S\), so \(G\ne-I\). Its negative eigenspace then has dimension one. Conversely, trace one implies \(G^2=I\). The isometry equation gives \(\operatorname{tr}(G^{-1})=\overline{\operatorname{tr}(G)}\). The characteristic polynomial is then \((X-1)^2(X+1)\) and \(N=G^2-I\) satisfies \(N^2=0\). The isometries \(I+N\) and \(I-N\) yield \(N^*JN=0\) by adding their equations. The Laurent form is anisotropic. Divide a hypothetical nonzero vector of zero norm by the maximal common power of \(t-1\) and evaluate at \(t=1\), where the form is positive definite and the vector is nonzero. Applying this to the columns gives \(N=0\). In particular a trace-one matrix satisfies \(JG=G^*J\).

Cyclic rotation of a reflection spelling conjugates its matrix. A global permutation of \(S,U,T\) preserves the kernel test on the square of an odd word. The transpositions \((S,U)\) and \((U,T)\) send \((a,b)\) to \((a^{-1},ab)\) and \((b^{-1},a^{-1})\) respectively. These transformations are compositions of the elementary Nielsen changes whose kernel invariance is checked in [Proofs/Nielsen.lean](../Proofs/Nielsen.lean). It is enough to analyze the chosen color \(T\).

## The plane stabilizer

Define \(K=\langle a,T\rangle\cong\mathbb Z*C_2\). In a reduced spelling in \(a=US\) and \(T\), the nonzero \(a\)-powers are words on \(S,U\) separated by \(T\). Its even subgroup is free on \(a,c\), where \(c=T a^{-1}T=b^{-1}ab\). Pairing successive occurrences of \(T\) produces these generators, and expanding nonzero powers in a reduced alternating \(a,c\) spelling proves freeness. Each element of \(K\) preserves the first coordinate line and the plane \(\langle e_2,e_3\rangle\). Its plane stabilizer of the line \(\langle e_3\rangle\) is exactly \(\langle a\rangle\).

To prove this, take the slope \(r=z/y\) on the plane over \(\mathbb Q(t)\), with valuation \(\nu\) at \(t^{-1}=0\). The two \(a\)-domains have \(\nu(r)>0\) and \(\nu(r)<0\), including zero and infinity with their extended valuations. The map of \(a^k\) is multiplication by \((-t^{-1})^k\). It sends the complement of its repelling domain into its attracting domain for \(k\ne0\). Conjugation by \(T\) gives the two \(c\)-domains. On either \(a\)-domain, the map
\[
r\longmapsto\frac{q-pr}{p+s\bar q r}
\]
has valuation zero and leading coefficient \(-1\). For positive valuation the constant contributions dominate and for negative valuation the terms in \(r\) dominate. At zero and infinity the same assertion follows by the corresponding homogeneous coordinates. The four domains are therefore disjoint and the slope 1 lies outside all four. A nonempty alternating word sends this slope into the domain of its last applied syllable, so the action of \(\langle a,c\rangle\) on the plane is faithful.

The \(a\)-powers fix infinity. Strip the exterior \(a\)-powers from any reduced word containing a \(c\)-syllable. Ping-pong from infinity sends the remaining word into a \(c\)-domain. Thus the even plane stabilizer of infinity is \(\langle a\rangle\). If an odd element \(hT\), with \(h\in\langle a,c\rangle\), fixed infinity, then \(hch^{-1}\) would also fix infinity because \(c\) fixes \(T(\infty)\). This is impossible in the abelianization of \(\langle a,c\rangle\), where the class of \(hch^{-1}\) is the class of \(c\). This proves the stabilizer assertion. It also proves that both plane off-diagonal entries of an element of \(K\setminus\langle a\rangle\) are nonzero. If either entry vanishes, orthogonality and invertibility force the other to vanish.

## Odd gaps and the local obstruction

In a cyclically reduced odd reflection word of length greater than one, all three colors occur. The nonempty gaps between occurrences of \(T\) alternate \(S,U\). An even gap is a nonzero power of \(a\). An odd gap has the form \(a^mS\). If there are \(n>0\) odd gaps, a cyclic rotation therefore writes the word as
\[
 k_1 S\,k_2 S\cdots k_n S,\qquad k_i\in K\setminus\langle a\rangle.
\]
Each \(k_i\) contains a \(T\), and consecutive occurrences of \(T\) inside it have nonempty even gaps, so they survive in the free product normal form.

With zero odd gaps the word lies in \(K\). Its square is in the even subgroup, where the plane action is faithful. The abstract square of the given cyclically reduced word is nontrivial. With one odd gap the word is \(hS\) for even \(h\in K\). Its trace equals the \((3,3)\) entry of \(h\), since \(h\) preserves the first coordinate line and its complement while \(S\) swaps the first two coordinates. If that entry is one, the norm of \(h e_3\) gives \(N(h_{23})+s=s\), so \(h\) fixes \(e_3\) and belongs to \(\langle a\rangle\). With two odd gaps the image of \(k_1 S k_2 S\) has zero \((1,2)\) entry and \((2,1)\) entry \((k_1)_{23}(k_2)_{32}\). Both factors are nonzero. This violates \(JG=G^*J\).

For three odd gaps let \(k_i=h_iT^{\epsilon_i}\) with \(h_i\in\langle a,c\rangle\), and denote the signed \(a,c\) exponents of \(h_i\) by \(m_i,n_i\). Odd parity gives \(\epsilon=(0,0,0)\) or, up to cyclic rotation, \(\epsilon=(0,1,1)\). Use the parameter \(x=-t\). At \(x=1\), both \(A\) and the matrix of \(c\) are identity, so the first derivative of \(h_i\) is \(m_iD-n_iT_0DT_0\), where \(D=\operatorname{diag}(-1,1,0)\) and \(T_0=T(1)\) in the parameter \(x\). The product with all \(h_i=1\) is an abstract involution in the two-color subgroup. Its contribution to the derivative of \(JG-G^*J\) vanishes. Since \(J'(1)=0\), that derivative is \(J(1)G'(1)+G'(1)^{\mathsf T}J(1)\). Multiplying the displayed small matrices gives the following components with indices starting at one.

| Parities | Component | Derivative |
| --- | --- | --- |
| \((0,0,0)\) | \((3,3)\) | \(-32(n_1+n_2+n_3)\) |
| \((0,1,1)\) | \((1,2)\) | \(-48n_1\) |
| \((0,1,1)\) | \((1,1)\) | \(16(m_1-n_1-m_2+n_3)\) |

For \((0,0,0)\) a candidate must have total signed \(c\)-sum zero. For \((0,1,1)\) it must have \(n_1=0\) and \(m_1-m_2+n_3=0\). General three-crossing words satisfying these equations still require analysis.

## Four and five occurrences

If \(T\) occurs \(r\) times, the parity of the number of odd gaps is \(1-r\) modulo two. Thus \(r\le3\) gives at most two odd gaps. For \(r=4\) the only new possibility is three odd gaps with one even gap. Rotate so the even \(K\)-factor comes first. It has the form \(T a^d T a^e=c^{-d}a^e\) with \(d\ne0\) because the even gap is nonempty. Each of the other two factors contains just one \(T\). This is the mixed-parity case of the derivative calculation and forces \(-d=n_1=0\), a contradiction.

For \(r=5\), the number of odd gaps is even. Zero and two are already excluded. If there are four, rotate so the unique even gap comes last. The word has the form
\[
(Ta^{m_0}S)(Ta^{m_1}S)(Ta^{m_2}S)(Ta^{m_3}S)(Ta^{m_4}),
\qquad m_4\ne0.
\]
Use the logarithmic derivatives at \(x=1\) for \(x=-t\). The first derivatives of the \((1,1)\) and \((1,2)\) entries of \(JG-G^*J\) are
\[
30(m_0-m_3)+18(m_1-m_2)+30m_4,
\qquad 48(m_0-m_3)+24(m_1-m_2).
\]
Their vanishing forces \(m_0=m_3+5m_4\) and \(m_1=m_2-10m_4\). After that substitution the third logarithmic derivative of the \((1,1)\) entry is
\[
720m_4(1-88m_4^2).
\]
It does not vanish for nonzero integer \(m_4\). The coefficient replay expands the product in the diagonal projector modes of \(A\). A term of Laurent degree \(d\) and exponent mode \(\alpha\) contributes \((d+\alpha\mathbin{\cdot}m)^j\) times its coefficient to its \(j\)-th logarithmic derivative. The two coordinates of \(J\) involved are both one, and inversion of \(x\) negates odd logarithmic derivatives.

## Six occurrences

With six appearances of \(T\) there are one, three, or five odd gaps. One odd gap was already excluded. Encode an odd gap by 1 and an even gap by 0, and attach the exponent \(m_i\) to the \(i\)-th gap, starting at zero. In every 0 position \(m_i\ne0\). There are four cyclic representatives with three odd gaps, \(111000,110100,110010,101010\), and one with five odd gaps, \(111110\). The replay checks the four three-gap rotation classes against all twenty binary strings with three ones.

Write \(D_\ell(i,j)\) for the \(\ell\)-th logarithmic derivative of the \((i,j)\)-entry of \(JG-G^*J\) at \(x=1\), with entry indices starting at one. The following computations use the same Laurent projector expansion as the five-occurrence calculation. The first derivatives of the indicated entries give the listed linear restrictions.

| Gap pattern | Entries of the first derivative used | Necessary equations | Next nonzero test |
| --- | --- | --- | --- |
| \(111000\) | \((1,2),(1,1)\) | \(m_0=m_2-m_4,\ m_3=-m_5\) | \(D_2(1,2)=288m_4m_5\) |
| \(110100\) | \((1,1)\) | \(m_2=0\) | |
| \(110010\) | \((1,2),(1,1)\) | \(m_0=m_2+m_4,\ m_5=0\) | |
| \(101010\) | \((2,2)\) | \(m_1=-m_3-m_5\) | See below |
| \(111110\) | \((1,1),(1,2)\) | \(m_0=m_4+4m_5,\ m_1=m_3-5m_5\) | See below |

For \(111000,110100,110010\), the displayed equations or the second derivative contradict nonzero even gaps directly. For \(101010\), substituting the first derivative condition gives
\[
\begin{aligned}
 D_2(1,2)&=48\bigl[m_3(m_0-m_4)+m_5(m_2-m_4)\bigr],\\
 D_3(1,1)&=-432m_3(m_3+m_5)\bigl[2(m_0-m_4)+3m_5\bigr].
\end{aligned}
\]
The even gaps have \(m_1m_3m_5\ne0\). The two equations therefore force \(m_0=m_4-3m_5/2\) and \(m_2=m_4+3m_3/2\). Under these additional substitutions,
\[
D_3(1,2)=630m_3m_5(m_3+m_5)\ne0.
\]
For \(111110\), after the two linear substitutions put \(d=m_2-m_3\). The cubic is
\[
D_3(1,1)=720m_5\left[2-3\left(d+\frac52m_5\right)^2-\frac{125}{4}m_5^2\right].
\]
Since \(m_5\) is a nonzero integer, the bracket is strictly negative. This completes the case of six appearances.

## Seven occurrences

The possible odd-gap counts are zero, two, four, and six. The first two are covered by the plane argument. Inversion reverses the gaps and preserves their parities. The even-gap exponents change sign, and odd gaps \(a^mS\) are involutions. Up to cyclic rotation and inversion, the four-odd patterns are \(0001111,0010111,0011011,0101011\), and the six-odd pattern is \(1111110\). The replay checks these equivalence classes by enumerating the binary gap strings.

For the four-odd patterns, impose the first logarithmic derivative equations before making the following substitutions.

- In \(0001111\), \(D_3(1,1)=72(m_4-m_5)(\tfrac{22}{25}(m_4-m_5)^2-1)\) forces \(m_4=m_5\). The first-jet equations then give \(m_1=-m_3+m_6\). The second derivative \(D_2(1,2)=288m_2(m_3-m_6)\) contradicts the nonzero even gaps \(m_1,m_2\).
- In \(0010111\), set \(u=m_2-m_4\), \(x=m_4-m_5\), and \(y=m_3\), where \(y\ne0\). The difference \(D_3(2,2)-18(u+7y)D_2(1,2)\) equals
  \[
  144y(5+90uy+470y^2-12xu-84xy).
  \]
  Its bracket is an odd integer.
- In \(0011011\), \(D_3(1,1)=720m_4(1-32m_4^2)\) cannot vanish because \(m_4\ne0\).
- In \(0101011\), \(D_2(1,2)=48m_4(-2m_2+m_5-m_6)\) gives \(m_5=m_6+2m_2\). Under this restriction \(D_3(2,2)=-5184m_2m_4^2\), with both factors nonzero at their even gaps.

For \(1111110\), set \(v=m_0-m_5\), \(x=m_3-m_4\), \(y=m_4-m_5\), \(h=m_4\), and \(e=m_6\ne0\). The first-jet equations give
\[
(m_0,\ldots,m_6)=(h-y+v,\ h-5v+14e,\ h+x+10v-35e,\ h+x,\ h,\ h-y,\ e).
\]
The second derivative \(D_2(1,2)\) evaluates to \(336(3ey-15v^2-2vx+100ve+8xe-175e^2)\). Thus for \(V=v/e\) and \(X=x/e\),
\[
y/e=(15V^2+2VX-100V-8X+175)/3.
\]
Substitute this relation. The replay subtracts the respective multiples \(1,2,1,2,4\) of \(D_3(1,1)\) from \(D_3(1,2),D_3(1,3),D_3(2,2),D_3(2,3),D_3(3,3)\). Each difference is \(e^3\) times a polynomial in \(V,X\), independent of \(h/e\). They must all vanish. Exact rational row reduction shows that the span of those five polynomials multiplied by monomials of degree at most two contains
\[
77V^5-1321V^4+8855V^3-28955V^2+46018V-28238.
\]
The rational root theorem reduces its possible roots to signed divisor ratios of \(28238\) and \(77\). Exact substitution rules them out. Since \(V=v/e\) is rational, this closes the seven-occurrence case.

The exclusion uses paper arguments with exact coefficient replays. No bound is placed on word length. The replay checks the three-crossing first-derivative coefficients by both the product rule and direct Laurent multiplication. It checks the five- and six-occurrence identities as polynomial equalities in the unrestricted exponents. The seven-occurrence replay applies the matrix product rule through order three and checks the resulting polynomial identities and the exact eliminant.

```sh
python3 -B notes/fold-reflection-color-count/check_first_jet.py
python3 -B notes/fold-reflection-color-count/check_third_jet.py
python3 -B notes/fold-reflection-color-count/check_seven_gaps.py
```
