# An angular bound for noncyclotomic reciprocal overlap factors

In the [three/two overlap notation](fold-seven-gap-three-two-reciprocal-bound.md),
let \(H=\max(|r|,|c|)\).
Every common non-root-of-unity zero of \(w,\bar w\) satisfies
\[
 H<2^{26}.
\]
This sharpens the previous \(2^{40}\) bound. The proof forces
two conjugates of a hypothetical zero into regions of incompatible
growth for the powers \(z^r,z^{-c}\).

## A discriminant bound for the angles of conjugates

Let \(\alpha\ne0\) be algebraic of degree \(D\ge2\), with
conjugates \(\alpha_j=R_j\xi_j\) where \(R_j>0\) and \(|\xi_j|=1\).
Write \(h=h(\alpha)\) for its absolute logarithmic height and
\[
 \gamma_j=\min(R_j,R_j^{-1})\xi_j,\qquad \rho=1-1/D.
\]
Let its primitive minimal polynomial have leading coefficient
\(a_D>0\). Its nonzero integral discriminant gives
\[
 \sum_{i\ne j}\log|\alpha_i-\alpha_j|\ge -(2D-2)\log a_D .
\]
For any indices,
\[
 |\alpha_i-\alpha_j|\le
 \max(1,R_i)\max(1,R_j)\,|1-\overline{\gamma_i}\gamma_j|.
\]
When the radii are on opposite sides of the unit circle this is
an equality. When both radii are at most one, use
\(|1-\bar u v|^2-|u-v|^2=(1-|u|^2)(1-|v|^2)\).
When both are at least one, divide the left side by
\(R_iR_j\) and apply that same disk identity.
Summing the log inequality and using
\(D h=\log a_D+\sum_j\log^+R_j\) bounds
\(\sum_{i\ne j}-\log|1-\overline{\gamma_i}\gamma_j|\)
by \(2D(D-1)h\).

For \(|u|\le1\), one has \(|1-\rho u|^2\ge\rho|1-u|^2\).
The off-diagonal terms of the regularized log sum therefore
increase by at most \(\frac12\log(1/\rho)\) each.
Each diagonal term is at most \(\log D\) by \(1-\rho=1/D\).
Expanding the regularized kernel by its absolutely convergent
power series gives
\[
 {\cal E}:=
 \sum_{n\ge1}\frac{\rho^n}{n}
 \left|\frac1D\sum_j\gamma_j^n\right|^2
 \ \le\ 2h+\frac1{2(D-1)}+\frac{\log D}{D}.
\]
Here \(\log(1/\rho)\le1/(D-1)\) by \(\log(1+x)\le x\).

For later comparison, the height formulas for \(\alpha,\alpha^{-1}\)
give \(D^{-1}\sum_j|\log R_j|\le 2h\).
Thus the \(n\)-th average of the \(\xi_j\)'s differs from
that of the \(\gamma_j\)'s by at most \(2nh\), using
\(1-\exp(-n|\log R_j|)\le n|\log R_j|\).

## Two sectors must each contain a conjugate near the circle

Suppose now that \(\alpha\) is a common zero of the overlap
and its reciprocal and that \(H\ge 2^{26}\).
The [height calculation for the reciprocal curve](fold-seven-gap-three-two-reciprocal-bound.md#convert-the-degree-bound-to-an-explicit-bound-on-the-phases)
gives \(h<5/(H-6)\). We claim \(D\ge30000\).

For \(D\ge3\), Voutier's explicit estimate gives
\[
 h>\frac{1}{4D}\left(\frac{\log\log D}{\log D}\right)^3 .
\]
[An effective lower bound for the height of algebraic numbers](https://arxiv.org/abs/1211.3110)

For \(3\le D\le31\) use \(\log\log 3>1/12\) and
\(\log 31<7/2\). For \(32\le D\le30000\) the denominator
\(D(\log D/\log\log D)^3\) increases with \(D\), and
\(\log30000<21/2\) and \(\log\log30000>23/10\).
Both resulting rational lower bounds exceed \(5/(2^{26}-6)\).
For \(D=1,2\) use the elementary bounds from the previous
reciprocal result. This proves the claim. The arithmetic
replay verifies the logarithmic estimates.

For an angular radius \(\tau\) and center \(\theta_0\), let \(f\)
be the periodic tent with height one at \(\theta_0\), zero outside
its arc of radius \(\tau\), and linear on each side of the center.
Its mean is \(\tau/(2\pi)\). Integrating the two linear pieces
gives, for nonzero \(n\),
\[
 |\widehat f_n|\le\min\left(\frac{\tau}{2\pi},
                                  \frac{2}{\pi\tau n^2}\right).
\]
Use the two tents \((\theta_0,\tau)=(2\pi/3,3/25),(\pi,1/5)\).
With \(T=8192\), the coefficient bounds and comparison of tails
with integrals give, for either tent,
\[
 \sum_{n=1}^T n|\widehat f_n|^2\le\tfrac18,\qquad
 \sum_{n=1}^T n|\widehat f_n|\le54,\qquad
 2\sum_{n>T}|\widehat f_n|\le \frac{100}{9T}.
\]
For the first two estimates split the ranges at \(17\) and \(10\)
for the two tents, respectively. The replay checks these bounds
using \(3<\pi<22/7\) and \(\log T<91/10\).

Fourier truncation, the comparison with the clipped averages,
and Cauchy–Schwarz now bound the difference between the empirical
angular mean of either tent and its circle mean by
\[
 2\sqrt{{\cal E}\rho^{-T}/8}+216h+\frac{100}{9T}.
\]
Since \(D\ge30000\), we have
\[
 \rho^{-T}\le\exp(T/(D-1))<4/3,\qquad
 {\cal E}\le 2h+\frac{1}{2\cdot29999}+\frac{21}{60000}.
\]
The first inequality uses \(\log(4/3)>2/7\).
The square-root term is therefore less than \(2/125\).
Each tent's circle mean exceeds \(21/1100\), while the
fraction of conjugates with \(|\log R_j|>1/256\) is at most
\(512h\). The exact inequality
\[
 \frac{21}{1100}>
 \frac{2}{125}+\frac{100}{9T}
       +\frac{(216+512)\cdot5}{2^{26}-6}
\]
implies that each tent is positive at a conjugate with
\(|\log R_j|\le1/256\).

## The two conjugates force incompatible phase ratios

For either selected conjugate \(z\), let \(\xi=z/|z|\).
The radial error in \(d=-1-z-z^{-1}\) is at most
\(2(\exp(1/256)-1)\le2/255\), using the exponential series.
In the first tent we have \(|d(\xi)|\le2(3/25)\) by the
derivative of \(2\cos\theta\) and \(d(e^{2\pi i/3})=0\).
In the second tent \( |d(\xi)-1|\le(1/5)^2\) by
\(2(1-\cos u)\le u^2\).
Hence the two conjugates satisfy, respectively,
\(|d|<1/4\) and \(|d-1|<1/20\).

At every conjugate of \(\alpha\) the reciprocal curve equations
give \(x=z^r,\ y=z^{-c}\) and
\[
 x+x^{-1}=\frac{d^4-\Delta^3}{d^3\Delta},\qquad
 y+y^{-1}=\frac{d^4+\Delta^3}{d^2\Delta}.
\]
The curve excludes zeros of \(d,\Delta\).
Write \(\lambda_x=\max(|x|,|x|^{-1})\) and likewise for \(y\).
For a trace \(S=x+x^{-1}\) we have
\(|S|-1\le\lambda_x\le |S|+1\).

In the first region set \(v=|d|\le1/4\). The inequalities
\(1-v^2\le|\Delta|\le1+v^2\) and the trace formulas give
\[
 \lambda_x v^3\ge
 \frac{(1-v^2)^3-v^4}{1+v^2}-v^3>3/4,\qquad
 \lambda_y v^2\le
 \frac{v^4+(1+v^2)^3}{1-v^2}+v^2<27/20 .
\]
The numerical bounds are checked at \(v=1/4\),
which weakens both inequalities. Since
\(16(3/4)^4>(27/20)^5\), this gives
\(\lambda_x^4>\lambda_y^5\).

For the second region put \(t=|d|\) and \(e=|\Delta|\), so
\(19/20\le t\le21/20\) and \(e\le41/400\). The trace formulas
give
\[
 e\lambda_x\le t+e^3/t^3+e,\qquad
 e\lambda_y\ge t^2-e^3/t^2-e.
\]
Use \(U=21/20+(41/400)^3/(19/20)^3+41/400\) for the first
upper bound and \(L=(19/20)^2-(41/400)^3/(19/20)^2-41/400\)
for the second lower bound. The replay verifies
\(L>0\) and \(U^4(41/400)<L^5\), giving
\(\lambda_x^4<\lambda_y^5\).

Each strict inequality requires its conjugate to be off the unit
circle. Since \(\lambda_x=\exp(|r|\,|\log|z||)\) and
\(\lambda_y=\exp(|c|\,|\log|z||)\), the first inequality forces
\(4|r|>5|c|\) and the second forces \(4|r|<5|c|\).
This contradiction proves \(H<2^{26}\).

The proof combines the existing curve height bound with an
elementary discriminant and Fourier argument. The replays below
use exact rational arithmetic for all numerical cutoffs. The
remaining phase region is outside the scope of this bound.

    python3 -B notes/fold-seven-gap-three-two-angular-bound/check.py
