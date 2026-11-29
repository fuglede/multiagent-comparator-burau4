# Residue-one pairs on reachable vertical inputs

The [rank-one calculation](exterior-rank-one-gaps.md) exhibits
two vertical inputs with equal constant and linear coefficients
that behave differently through \(MJMJ\). The right-hand padding
and the preceding square run give the additional coefficients
for the following family. Let \(U_0\) be any positive word in
\(H,Q,K\), possibly empty. Consider
\[
   V U=M^\ell J M^{3m+1} J M^{3n+2} H^h Q U_0,
   \qquad k=n+\mathbf 1_{h=0}.
\]
All four exponents are nonnegative. The table gives sufficient
left operators for region preservation. Each such factor is a
proper inclusion by the [region argument](exterior-cone-inclusion.md).

| Input parameters | Final square count | Left operator |
| --- | --- | --- |
| \(k>0\) | \(\ell\equiv1,2\pmod3\) | identity |
| \(k>0\) | \(\ell=3j\), \(jk\ne1\) | \(Q\) or \(K\) |
| \(k>0\) | \(\ell=3j\), \(jk=1\), and \(m+n+h>0\) | \(Q\) |
| \(m=n=h=0\) | \(\ell=3\) | \(H\), or \(Q\) if \(U_0\) is nonempty |
| \(k=0\) | \(\ell\equiv0,2\pmod3\), or \(\ell\equiv1\) with \(h=1\) or \(m>0\) | identity |
| \(k=0,\ h\ge2,\ m=0\) | \(\ell\equiv1\pmod3\) | \(Q\) or \(K\) |

The exceptional choice is \(m=n=h=0,\ell=3\). Write
\(E_0=M^3 J M J M^2 Q\) for its factor with \(U_0\) empty.
For \(QE_0\), the primal first-row valuations are
\((-8,-7,-8)\), so the region test fails. The coefficient
of the entire primal matrix at order \(-8\) is
\[
 \begin{pmatrix}6&0&1\\-1&0&0\\0&0&0\end{pmatrix}.
\]
The leading normalized primal columns of \(H,Q,K\) are,
up to sign, \(e_1,e_1,(1,-1,-1)^{\mathsf T}\), and each
has both other columns zero. Multiplying by one such
positive operator on the right gives a nonzero first
column entry at the new minimum and zero off-diagonal
entries in the first row. Any further factors of \(U_0\)
preserve the region on their own. The other repair
\(HE_0\) passes the exact row test directly. Both repairs
thus work with unbounded positive words on the right.

## What the right-hand padding fixes

If the normalized input to \(V\) has a nonzero first constant,
the unit pivot keeps it. In the other case write the leading
pair as \((0,c)\), with \(c\ne0\). Immediately after \(Q\),
\(W\) begins with \(ct\). When \(h>0\), every one of the
following \(H\)'s divides by one power of \(t\), since
a nonzero first constant at any earlier point would survive.
The second constant stays \(c\) and \(W\) is multiplied by
\(-t\) each time. Thus at the input to \(V\)
\[
 W=(-1)^h c t^{h+1}+O(t^{h+2}).
\]

Use the normalized moving residuals \(E\) for a square and
\(L\) for a unit, as in the
[mixed-run jets](exterior-mixed-square-runs.md).
After \(M^{3n+2}\) the first residual constant is zero,
the second is \(w=-(-1)^n c\), and the first linear
coefficient is \(y_1=-k w\).
This uses \(E^2\) and the first-order binomial expansion
of \(E^{3n}\). In particular \(y_1=0\) exactly when
\(n=0\) and \(h\ge1\). In that case the first quadratic
coefficient \(y_2\) is \(-c+[t^2]W\), since the first
row of \(E^2\) starts with \((-t^2,1+t+t^2)\).
Thus \(y_2=2w\) for \(h=1\) and \(y_2=w\) for \(h\ge2\).

## A nonzero first linear coefficient

The first \(J\) divides out its usual residual \(t\)
and one extra \(t\). Its now-leading pair is
\((w,y_1-w)\). The \(3m+1\) squares rotate this to
\(\pm(y_1,-w)\). If \(y_1\ne0\), the second \(J\)
therefore takes out only its usual factor and gives
leading pair \(\pm(0,y_1)\). One or two trailer squares
modulo three give a nonzero first constant.

For \(\ell=3j\), the leading pair stays vertical.
Before those final square triples, the first linear
coefficient is \(\pm(y_1-w)\) with the same sign as
the second constant. The triple formula changes their
difference to \(\pm(-w-j y_1)=\pm(jk-1)w\).
If nonzero it gives the \(Q\) or \(K\) recovery.

The remaining case here is \(j=k=1\). Let \(b=w_1\)
be the second linear coefficient before the first delayed unit,
and let \(a=y_2\) be the first quadratic coefficient there.
Ignoring the common sign from the square powers, the first
delay gives jet \((w,b-2w,-2w,a-b)\), in the order
\((y_0,y_1,w_0,w_1)\). The \(3m+1\) squares give
constant \((-w,-w)\) and linear coefficients
\((a-2w,-b-3mw)\). After the second unit and three
final squares the residual has first linear coefficient
equal to its second constant \(w'_0=-w\). Its quadratic
recovery expression is
\[
 y'_2-w'_1-w'_0=-(a+b)+(2-3m)w .
\]
This follows by applying \(L\) through degree two, then
\(-E^3\) through degree two. In the last step the
quadratic coefficient of its top-right entry is zero.

When the core's \(X\) leads early, the output is already in
the region. In the remaining critical case, factor out the
residual order. With \([t]X\ne0\), the first two linear terms
after \(Q\) differ by \([t]X\), which recovers the pair.
With \([t]X=0\), the degree-two coefficient of the second
row of the scaled \(Q\) is exactly \(y'_2-w'_1-w'_0\).
Indeed the moving ratio \(q_Y(0)=1\) from the last square
adds \([t^2]X\) to the raw \(Y\) coefficient and the second
row of \(Q\) subtracts it. Its third row \(-tX\)
has order at least three.

For \(n=0,h=0\), a critical \(X\) implies that the linear
coefficient of \(X\) immediately after \(Q U_0\) was zero.
A nonzero first linear coefficient survives the rightmost
square and every subsequent square or unit. The initial
\(Q\) rows therefore give \([t]Y=[t^2]W\) at the entry to
\(V\). Applying \(E^2\) with \([t]W=c\) gives \(a+b=2w\).
The recovery expression is then \(-3mw\).
For \(n=1,h\ge1\), apply \(-E^3\) after \(E^2\) and use
\([t]W=0\). If the input second linear coefficient is \(d\),
the resulting first quadratic and second linear coefficients,
with the common sign removed, are \([t^2]W+d\) and \(-d-3c\).
Thus \(a+b=(3+\mathbf 1_{h=1})w\) and recovery is nonzero
for every \(m\). These are the two quadratic repair rows
of the table when \(jk=1\).

## Two successive unit delays

When \(y_1=0\), after the first delay the leading pair
is \((w,-w)\) and the two linear coefficients are
\((w_1-w,y_2-w_1)\).
The \(3m+1\) squares give pair \(\pm(0,-w)\), with
first linear coefficient \(\pm(y_2+(m-1)w)\)
using the same sign. The second \(J\) therefore delays
once more. Its new constants are
\(\pm(-w,y_2+mw)\). Zero, one, or two trailer squares
modulo three give first constant equal up to sign to
\[
             -w,\qquad y_2+(m-1)w,\qquad y_2+mw .
\]
Use \(y_2=w\) or \(2w\) from the actual padding. Only
\(h\ge2,m=0,\ell\equiv1\pmod3\) needs recovery.

In this last case \(n=0\) also, so consider the
fixed scaled core \(MJMJM^2\) before any extra square triples.
The two pivot minors for its first residual coordinate begin
in orders 18 and 14 on the \(Y\) and \(W\) columns, with
coefficient one on the latter at 14. The second residual
coordinate starts at 16 with coefficient minus one on
the \(Y\) column, and its \(W\) column starts at 16.
These are exact coefficient checks of six small matrices.
Since \(W\) now starts in degree at least three, after
extracting \(t^{16}\) the leading pair is \((0,-c)\)
and the first linear coefficient is \([t^3]W\), equal
to \(c\) for \(h=2\) and zero otherwise. The area is positive.
Any further square triples preserve nonnegative area, so
a left \(Q\) or \(K\) completes recovery. The third
coordinate bound in the regular branches follows from
\(W=q_WX+R_W\) with \(q_W\) divisible by \(t\).

Lean checks the linear expansion under arbitrarily many square
triples, the double-delay coefficient formulas, and the quadratic
recovery identity. The Laurent replay checks the repairs, both
double-delay leading directions, and the tie in the exceptional
region test.
