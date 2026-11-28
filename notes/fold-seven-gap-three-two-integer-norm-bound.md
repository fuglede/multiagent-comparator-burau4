# An integral norm cutoff for reciprocal roots of the seven-gap overlap

In the [seven-gap three/two split](fold-seven-gap-three-two-unit-axis.md),
write
\[
 d=-1-z-z^{-1},\qquad \Delta=1-d^2,\qquad
 w=\Delta z^{-c}+d\Delta z^r-d^2,
\]
where \(r,c\) are integers. Every common non-root-of-unity zero of
\(w\) and \(\bar w=w(z^{-1})\) satisfies
\[
 \max(|r|,|c|)<336.
\]
The proof bounds all conjugates of an algebraic integer by means
of explicit products of cyclotomic trace polynomials.

## Reciprocal equations and integrality

At a common root \(z\ne0\), neither \(d\) nor \(\Delta\) vanishes.
Put \(x=z^r\), \(y=z^{-c}\), and \(A=d^2/\Delta\). The two overlap
equations give
\[
 y+dx=A,\qquad y^{-1}+d x^{-1}=A.
\]
Multiplying the equations for \(y,y^{-1}\), and likewise those
for \(x,x^{-1}\), gives
\[
 x+x^{-1}=\frac{d^4-\Delta^3}{d^3\Delta},\qquad
 y+y^{-1}=\frac{d^4+\Delta^3}{d^2\Delta}.
\]
Write \(L_j(u)\) for the integer polynomial satisfying
\(L_j(z+z^{-1})=z^j+z^{-j}\) for \(j\ge0\).
The recurrence \(L_0=2, L_1=u, L_{j+1}=u L_j-L_{j-1}\) shows
that \(L_j\) is monic for \(j\ge1\). Hence \(d\) satisfies
\[
 d^4-\Delta^3-d^3\Delta L_{|r|}(-1-d)=0,
 \qquad
 d^4+\Delta^3-d^2\Delta L_{|c|}(-1-d)=0.
\]
Let \(H=\max(|r|,|c|)\) and assume \(H\ge336\). The first
polynomial is monic up to sign when \(|r|=H\), since the last
term has degree \(|r|+5>6\). The second has the same property
when \(|c|=H\), with last degree \(|c|+4>6\). Thus \(d\) is an
algebraic integer. Every embedding of \(\mathbb Q(d)\) extends
to an embedding of \(\mathbb Q(z)\), whose image of \(z\) is a
common root with the same \(r,c\).

## Two radius bounds

Simultaneously negating the phases preserves the common roots,
and inversion of a common root also preserves the equations and
\(d\). Choose the phase signs once so that \(r\ge0\), with \(c\ge0\)
if \(r=0\). For each common root, invert if necessary to write
\(z=R e^{i\theta}\) with \(R\ge1\). Let
\[
 t=|d|,\qquad e=|\Delta|,\qquad
 D=-1-2\cos\theta,\qquad \delta=R+R^{-1}-2.
\]
For any real \(\beta\), direct expansion of the real and imaginary
parts of \(d\) gives
\[
 |d-\beta|^2=(D-\beta)^2+[3-D-\beta(D+1)]\delta+\delta^2.
\]
In particular \(t^2=D^2+(3-D)\delta+\delta^2\ge3\delta\), by
completing the square in \(D\). The coefficient of \(\delta\)
in the displayed formula lies in \([0,8]\) when \(D,\beta\in[-3,1]\),
as follows from the four corners of this bilinear expression.

### Case I. \(r\ge |c|\) or \(c\ge0\)

Here \(|x|\ge\max(1,|y|)\), so for \(t>1\),
\[
 t-1\le |y+dx|=t^2/e\le t^2/(t^2-1).
\]
At \(t=9/4\), \((t-1)(t^2-1)-t^2=1/64\), and this polynomial
is increasing for \(t\ge9/4\). Consequently \(t<9/4\).
If \(D<-9/4\), then \(\cos\theta>0\) and
\(\operatorname{Re} d=D-\delta\cos\theta\le D\), contradicting
\(t<9/4\). Thus \(D\in[-9/4,1]\).

Suppose \(R\ge36/35\). Then \(\delta\ge1/1260\) and
\(t^2\ge3\delta>1/21^2\). We also have
\[
 |d-1|=|z+1|^2/R\ge\delta,
 \qquad |d+1|=|z-i||z+i|/R\ge (R-1)/R.
\]
In the second bound each distance is at least \(R-1\) and one
is at least one. Thus both \(|d-1|\) and \(|d+1|\) are at least
\(1/1260\), and one is at least one since their difference before
absolute values has magnitude two. This gives \(e\ge1/1260\).

If \(H=r\), the trace equation gives
\[
 R^H\le |x+x^{-1}|+1\le t/e+e^2/t^3+1.
\]
This upper bound is less than 10,000 in each of the three ranges
\(t\le1/8\), \(1/8\le t\le1/2\), and \(t\ge1/2\).
For the first two use \(1-t^2\le e\le1+t^2\) and the respective
lower bounds \(1/21\) and \(1/8\) on \(t\). For the third use
\(1/1260\le e\le97/16\). If \(H=c>r\), the inverse overlap gives
\(R^H\le t^2/e+t\), also less than 10,000 by \(t<9/4\).
The exact replay checks these rational inequalities and
\((36/35)^{336}>10000\). We conclude \(R<36/35\) and
\(\delta<1/1260\).

### Case II. \(0<r<-c\)

This is the remaining phase class after the sign choice.
Here \(|y|\ge |x|\ge1\) and \(H=-c\). The inverse equation gives
\(t^2/e\le1+t\). If \(t\le11/20\), the forward equation would
instead imply
\[
 t^2/e=|y+dx|\ge(1-t)|y|\ge1-t\ge9/20,
 \qquad t^2/e\le121/279<9/20.
\]
Thus \(t>11/20\). Using \(t\le1+R+R^{-1}\le 3R\) and the second
trace identity gives
\[
 R^H\le t^2/e+e^2/t^2+1
 \le 1+t+(1+t^2)^2/t^2+1
 <9R^2+3R+8\le20R^2.
\]
The replay verifies \((101/100)^{334}>20\), so
\(R<101/100\) and \(\delta<1/10100\).

With this radial bound the possible values of \(D\) lie in
\[
 [-3,-13/10]\ \cup\ [-41/50,-27/50]\ \cup\ [27/50,41/50].
\]
Indeed \(|D|\le27/50\) would give \(t^2\le(11/20)^2\) by the
explicit formula above. The other removed intervals are
\([-13/10,-41/50]\) and \([41/50,1]\). On them the replay compares
\(t^4\) against \((1+t)^2 e^2\), using
\[
 e^2=(1-D+\delta)^2\big((D+1)^2+4\delta+\delta^2\big).
\]
This follows by the radius formula for \(d-1\) and \(d+1\).
On each rational cell \([a,b]\) in these two intervals use
\(t^2\ge\min(a^2,b^2)\), \(t\le\max(|a|,|b|)+1/40\), and the
upper bound for \(e^2\) obtained by taking \(D=a\) in the first
factor and the largest endpoint value of \((D+1)^2\) in the
second, with \(\delta=1/10100\). The bound on \(t\) follows
from \(t^2=D^2+(3-D)\delta+\delta^2\). All 2,640 comparisons
contradict \(t^2/e\le1+t\).

## Integer polynomials on the two regions

For \(n\ge1\), let \(\Psi_n(d)\) be the monic polynomial whose
roots are the distinct values \(-1-\zeta-\zeta^{-1}\) for
primitive \(n\)-th roots \(\zeta\). These are integer polynomials.
For \(n\ge3\), divide \(\Phi_n(z)\) by its middle monomial and
express the result using the polynomials \(L_j(-1-d)\).
The cases \(n=1,2\) give \(d+3\) and \(d-1\) respectively. Use
\(P_i=\prod_n\Psi_n^{m_{i,n}}\) with the following multiplicities.

| Case | Nonzero \((n,m_{i,n})\) | Degree |
| --- | --- | ---: |
| I | \((2,1),(3,1),(4,1),(5,1),(6,1),(7,1)\) | 9 |
| II | \((1,4),(4,3),(5,3),(6,4),(7,3),(9,1),(10,1),(12,3),(18,2),(26,1),(30,1)\) | 53 |

The replay isolates the real roots \(\beta\) of each factor by
rational intervals of width at most \(10^{-7}\). It subdivides
the allowed \(D\) intervals into rational cells of length at
most \(1/4000\). For each cell and root interval, it bounds
\((D-\beta)^2\) using endpoint distances and
\(3-D-\beta(D+1)\) using the four corners. Taking the maximum
allowed \(\delta\) in the nonnegative terms gives a rational
upper bound on each squared root distance. It multiplies these
bounds with the indicated multiplicities. This verifies
\(|P_1(d)|^2<99/100\) and \(|P_2(d)|^2<1/2\) in their respective
regions, on 13,000 and 9,040 cells.

A zero of \(\Psi_n(d(z))\) makes \(z+z^{-1}=\zeta+\zeta^{-1}\)
for a primitive \(n\)-th root of unity \(\zeta\), and hence
\(z=\zeta\) or \(\zeta^{-1}\). Therefore \(P_i(d)\) is nonzero
when the common root is noncyclotomic. Every conjugate of \(d\)
is in the same phase class I or II, so every conjugate of
\(P_i(d)\) has modulus less than one. This contradicts its
nonzero integer field norm and proves \(H<336\).

The square of radius 335 remains a finite reciprocal-root test.
This paper argument uses an exact rational replay outside Lean.
Run from the repository root with Python and SymPy.

```sh
python3 -B notes/fold-seven-gap-three-two-integer-norm-bound/check.py
```
