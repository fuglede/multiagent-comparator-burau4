# Seventh cyclotomic factor in a general 3/2 overlap

Let \(r=a_1-a_3\) be arbitrary, \(c=c_1-c_2\), and write
\[
 p=d^2-d\Delta z^r,\quad q=\Delta z^c,\quad
 w=\bar q-p=F+\Delta\bigl(z^{-c}-1+d(z^r-1)\bigr),\quad
 F=\Delta-(d^2-d\Delta)=z^{-3}\Phi_7(z).
\]
Then \(F\) divides \(w\) precisely when \(7\mid r,c\), and it occurs
with multiplicity one. Moreover, if \((r,c)\ne(0,0)\), neither first
axis coordinate can be associate to \(F\).

For the divisibility, take \(\zeta_2=e^{4\pi i/7}\), where \(d\) is
negative and \(-1<d<0\). If \(w(\zeta_2)=0\) then
\(\zeta_2^{-c}+d\zeta_2^r=1+d\). The left side is a difference of
complex numbers of lengths \(1\) and \(-d\). Equality in the reverse
triangle inequality forces them to have the same phase. Since their
difference is positive real, both \(\zeta_2^{-c}\) and
\(\zeta_2^r\) are one. Conversely the divisibility follows directly
if \(7\mid r,c\).

For \(j=2,3\), write \(\zeta_j=e^{2\pi i j/7}\) and \(d_j=d(\zeta_j)\).
If \(7\mid r,c\), division by \(F\) at its simple roots gives
\[
 h(\zeta_j)= (w/F)(\zeta_j)
 =1+\frac{\Delta(\zeta_j)(d_j r-c)}{\zeta_j F'(\zeta_j)},\qquad
 |\zeta_j F'(\zeta_j)|=\frac{7}{|\zeta_j-1|}.
\]
The denominator in the first formula is purely imaginary, since
\(F\) is real reciprocal. Thus \(h\ne0\) at \(\zeta_j\) and the
multiplicity is one. If one of \(a,b\) is associate to \(F\), then
at either root the two norms are \(0,|h(\zeta_j)|^2\).
Also \(p=q=\Delta\) at the roots. The required axis norm numerator is
therefore
\[
 1-\Delta(\zeta_j)^2\left(2+
     \frac{(d_jr-c)^2|\zeta_j-1|^2}{49}\right).
\]
It cannot be negative, because
\(N(\eta)=s(2-N(a)-N(b)-pq-\overline{pq})\) and \(s(\zeta_j)>0\).

The seventh-root cubic gives
\(-14/25<d_2<-1/2\) and \(4/5<d_3<81/100\).
To check the rational intervals, \(v_j=2\cos(2\pi j/7)\)
is a root of \(v^3+v^2-2v-1\).
For \(j=2\) use the opposite signs at \(-1/2,-11/25\)
and strict decrease on \((-1,0)\). For \(j=3\) use the
opposite signs at \(-181/100,-9/5\) and strict increase on
\((-2,-3/2)\). These ranges contain the relevant cosine values by their
angles, and \(d_j=-1-v_j\).
At \(j=2\), if \(|d_2r-c|\ge2\), the subtracted term exceeds
\((429/625)^2(2+8/49)>1\).
At \(j=3\), if \(|d_3r-c|\ge11\), it exceeds
\((34/100)^2(2+121\cdot(19/5)/49)>1\).
We used \(|\zeta_j-1|^2=3+d_j\) in both estimates.

For \(|r|\ge14\), one of these thresholds holds since
\(|(d_3-d_2)r|>(13/10)14>2+11\). For \(|r|=7\), the
distance of \(d_2r\) from \(7\mathbb Z\) exceeds
\(7(1-14/25)>2\). For \(r=0\) and nonzero \(c\) divisible by
seven, \(|d_2r-c|\ge7\). Thus one specialization gives a
negative numerator in every nonzero parameter pair with \(7\mid r,c\).
The overlap at \(r=c=0\) is \(F\) itself, so a unit is forced.
