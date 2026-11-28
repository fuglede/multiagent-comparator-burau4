# An explicit bound for reciprocal factors in the three/two overlap

In the [seven-gap three/two split](fold-seven-gap-three-two-affine-exceptions.md),
write \(r=a_1-a_3\), \(c=c_1-c_2\), \(d=-1-z-z^{-1}\), and
\(\Delta=1-d^2\). The overlap of the connector entries is
\(w=\Delta z^{-c}+d\Delta z^r-d^2\), with Laurent inversion denoted by
a bar. If \(w\) and \(\bar w\) have a common non-root-of-unity zero,
then
\[
 \max(|r|,|c|)<2^{40}.
\]
In particular this bounds every noncyclotomic reciprocal factor.
The argument uses the function field of the fixed common-zero
curve, an elementary short relation, and Voutier's height bound.

## The common-zero curve

Use coordinates \(z,x,y\) on the three-dimensional torus and put
\(A=d^2/\Delta\). At a common zero, neither \(d\) nor \(\Delta\) can
vanish. If \(d=0\) the overlap is \(y\), and if \(\Delta=0\) it is
\(-1\). The two equations of the curve are
\[
 y+dx=A,\qquad y^{-1}+d x^{-1}=A.
\]
They imply
\[
 x+x^{-1}=\frac{A^2-\Delta}{Ad},\qquad
 y+y^{-1}=\frac{A^2+\Delta}{A},\qquad
 y=A-dx=\frac{\Delta}{A}+\frac d x.
\]
For example, multiplying the second curve equation by \(xy\) and
substituting \(y=A-dx\) gives the first trace identity. Eliminating
\(x\) in the same way gives the second.

The curve is given over the open \(z\)-line where \(z,d,\Delta\ne0\)
by the monic quadratic in \(x\) from the first trace identity, with
\(y=A-dx\). In the ring defined by this quadratic, \(x\) is a unit
because the constant coefficient of the quadratic is one. Also
\((A-dx)(A-d/x)=1\), so \(y\) is a unit and the two equations hold.
No irreducible factor of the monic quadratic can depend on \(z\)
alone. Thus every irreducible component dominates the \(z\)-line.
The sum of the degrees of the projection \(z\) on their smooth
projective models is at most two. Indeed the quadratic has degree
two over \(\mathbb C(z)\).

Expressed in \(d\), the two trace functions are
\[
 S_x=\frac{d^4-\Delta^3}{d^3\Delta},\qquad
 S_y=\frac{d^4+\Delta^3}{d^2\Delta}.
\]
They have rational degree at most six, while \(d\) has rational
degree two in \(z\). As a function of \(x\), \(x+x^{-1}\) has
rational degree two, and likewise for \(y\). The degree of a
composite of nonconstant rational maps is the product of the
degrees. Consequently, on each component, the degrees of \(x,y\)
are at most six times that of \(z\). The respective sums over
components are at most twelve each.

## No component has a monomial relation

On any one of the smooth projective models take a place above a
zero of \(d\). Such places exist because \(z\) is nonconstant there.
If \(v(d)=e>0\), then \(v(z)=0\), \(v(\Delta)=0\), and \(v(A)=2e\).
The function \(x+x^{-1}\) has valuation \(-3e\), which forces
\(v(x)=\pm3e\). If \(x\) has a pole, \(dx\) dominates \(A\) in
\(y=A-dx\), so \(v(y)=-2e\). If \(x\) vanishes, \(A\) dominates
\(dx\), so \(v(y)=2e\). The two signs agree.

At a place above \(\Delta=0\), let \(v(\Delta)=e>0\). There
\(v(z)=v(d)=0\) and \(v(A)=-e\). Now \(v(x+x^{-1})=-e\), giving
\(v(x)=\pm e\). On the zero branch \(y=A-dx\) gives \(v(y)=-e\).
On the pole branch \(y=\Delta/A+d/x\) gives \(v(y)=e\), since the
summands have valuations \(2e,e\). The signs are opposite.

If \(z^{b_0}x^{b_1}y^{b_2}\) is constant and nonzero on a component,
the valuations give \(3b_1+2b_2=0\) and \(b_1-b_2=0\). Thus
\(b_1=b_2=0\), and then \(b_0=0\) since \(z\) is nonconstant.
In particular no component is contained in a nontrivial monomial
relation, whether translated or through the identity.

## A square-root bound on the root degree

Suppose \(\alpha\) is a common zero of the univariate overlaps,
\((z,x,y)=(\alpha,\alpha^r,\alpha^{-c})\), and put
\(H=\max(|r|,|c|)\). Take \(H\ge4\) and
\(L=\lceil\sqrt{2H}\rceil\le2\sqrt H\). The \((L+1)^2\) integers
\(i r-j c\) for \(0\le i,j\le L\) lie in an interval of length at
most \(2LH\). Two distinct choices of \((i,j)\) have values differing
by at most \(2H/(L+2)<L\), including a possible repeated value.
Taking the differences gives a nonzero relation
\(b_0+b_1r-b_2c=0\) with \(|b_i|\le L\).

On each component, the rational function \(z^{b_0}x^{b_1}y^{b_2}\)
is nonconstant by the valuation argument. The number of its
preimages of one is at most its degree, which is bounded by the
sum of \(|b_0|,|b_1|,|b_2|\) times the respective coordinate-function
degrees. This follows by bounding pole orders, with inverse
functions having the same degree. Summing over components gives
at most \(26L\) points. Every conjugate of \(\alpha\) yields a
point there with the same integer phase differences, and distinct
conjugates have distinct \(z\) coordinates. Thus
\[
 D=[\mathbb Q(\alpha):\mathbb Q]\le26L\le52\sqrt H.
\]

## Convert the degree bound to an explicit bound on the phases

Write \(h\) for the absolute logarithmic Weil height. At an
Archimedean place,
\(\max(1,|x+x^{-1}|)\ge\tfrac12\max(|x|,|x|^{-1})\), by the reverse
triangle inequality when the larger magnitude is at least two.
The corresponding non-Archimedean estimate holds without the
factor one half by the ultrametric inequality. Summing and using
the product formula gives \(2h(x)\le h(x+x^{-1})+\log 2\), and the
same holds for \(y\).

For a rational function of degree at most \(n\) with integral
numerator and denominator, its evaluated height is at most
\(n\) times the argument height plus the log of the larger
coefficient absolute sum. This follows place by place after
homogenizing in numerator and denominator. The coefficient sums
of the numerator and denominator for \(d\) are at most three.
For \(S_x,S_y\) as rational functions of \(d\), they are at most
nine. Since \(h(\alpha^m)=|m|h(\alpha)\), the trace formulas give
\[
 (H-6)h(\alpha)\le4\log 3+\tfrac12\log 2<5.
\]

For \(D\ge3\), Voutier's explicit lower bound at a non-root of
unity is
\[
 h(\alpha)>\frac1{4D}\left(\frac{\log\log D}{\log D}\right)^3.
\]
[An effective lower bound for the height of algebraic numbers](https://matwbn.icm.edu.pl/ksiazki/aa/aa74/aa7417.pdf)

For \(3\le D\le31\), use \(\log D<5\) and
\(\log\log D>1/32\), giving \(h(\alpha)>10^{-9}\). The latter
logarithmic bound follows from \(e^{21/20}<3\) and
\(\log(1+1/20)\ge1/21\). For \(D=1\), a nonzero rational
non-root of unity has height at least \(\log 2\). For \(D=2\),
an irreducible noncyclotomic polynomial has Mahler measure at
least \(3/2\). This is immediate if its leading or constant
coefficient has magnitude at least two. Otherwise it is monic
up to sign with constant \(\pm1\). A nonreal conjugate pair
then has constant one and gives a cyclotomic polynomial, since
the linear coefficient is in \(\{-1,0,1\}\). In the real case
the quadratic formula makes the larger root magnitude at least
\((1+\sqrt5)/2\). Thus all degrees at most 31 give
\(H<5\cdot10^9+6<2^{40}\).

For \(D\ge32\), assume \(H\ge2^{40}\) and put \(U=52\sqrt H\).
Then \(D\le U\), and \(t(\log t/\log\log t)^3\) is increasing
for \(t\ge32\), since \(\log\log t>1\). We have
\(\log U\le(2/3)\log H\) from \(52^6<2^{40}\).
Also \(\log U>3+(40/3)>e^{5/2}\), using \(\log 2>2/3\)
and \(e<3\), so \(\log\log U>5/2\). The lower bound then gives
\[
 h(\alpha)>\frac{(15/4)^3}{208\sqrt H(\log H)^3}.
\]
Combining with the upper bound and \(H-6\ge H/2\) yields
\[
 \frac{\sqrt H}{(\log H)^3}<2080(4/15)^3.
\]
The function on the left is increasing for \(\log H>6\).
At \(H=2^{40}\) it is greater than \(2^{20}/28^3\), since
\(\log 2<7/10\). This rational number exceeds \(2080(4/15)^3\),
a contradiction. Hence \(H<2^{40}\) in all cases.

The proof uses the cited height estimate and paper arguments for
the curve and degree bounds. The coefficient sums and numerical
inequalities have an exact rational replay outside Lean.
The resulting box has not been enumerated.

```sh
python3 -B notes/fold-seven-gap-three-two-reciprocal-bound/check.py
```
