# Isolated positive turns of magnitudes three and four

Write \(Q=H^2T\), \(M=H^2T^{-1}\), and \(J=HT^{-1}\), in the
Laurent folding frame. Use the table of exterior-square reset blocks
\[
\mathcal C=\{M^3,QM,QM^2,QM^3,HM,HM^2,HM^3,JM,JM^2\}.
\]
The clearing factors are \(H^k B\) with \(B\in\mathcal C\) and \(k\ge0\).
[Exterior-square frame and reset table](exterior-turns.md)

Every nonempty cyclic product of clearing factors and positive factors
\(Q,HQ,H^2Q\) has nonidentity Laurent matrix if between consecutive
clearing factors there is at most one factor from \(\{HQ,H^2Q\}\).
There may be arbitrarily many \(Q\)'s on either side of it. Products
with no clearing factor are detected with arbitrary \(Q,HQ,H^2Q\).
The same conclusion holds after the signed turn transfer for folding
words that factor in this way.

With \(JM,JM^2\) omitted from the clearing table, the isolated positive
factor may be \(H^hQ\) for any \(h\ge1\). The proof for this larger
range is given below. Products with no clearing factor also admit
arbitrary positive weights, by the same leading-pair argument.

## Exact coordinates

Use the exterior coordinates \((X,Y,Z)\) of the previous proof. Set
\(P=t\bigwedge^2 Q\) and \(F=t\bigwedge^2 H\) in those coordinates.
Normalize by the minimum valuation of the first two coordinates. The
third coordinate is polynomial throughout this argument. Denote the
first jets by
\[
X=a+bt+x_2t^2+O(t^3),\quad Y=c+kt+y_2t^2+O(t^3),\quad Z=e+O(t).
\]
The leading pair is nonzero. On that pair \(P\) acts by
\((a,c)\mapsto(c,c-a)\); it never needs a common division.
When \(a\ne0\), \(F\) gives pair \((-a,-a)\) and normalized derivative
difference \(k'-b'=c-a\). When \(a=0\), one divides by \(t\) and
obtains pair \((-b-c,-b)\). This pair is nonzero because \(c\ne0\).
The third coordinate of \(F\) is \(-t^2 Z\), so this division keeps it
polynomial. Every \(P\) contributes drop one and every \(F\) contributes
a nonnegative drop in unscaled coordinates. This already detects all
products with no clearing factor, by starting from \((1,0,0)\).

Write \(L=X+tY\) and \(D=X-Y\). The following identities will be used
when \(F\) acts twice and the first coordinate can still vanish:
\[
\begin{aligned}
L(Fv)&=-L(v), & L(Pv)&=Y-t^2 Z, &L(P^2v)&=(t-1)D-t^2 Z,\\
D(F^k v)&=t^k D+t^{k+3}(1-(-t)^k)Z, & Z(F^k v)&=(-t^2)^k Z.
\end{aligned}
\]
Here \(v\) denotes the input column. The last two follow from
\(D(Fv)=tD+t^4(1+t)Z\) and the third row.

## The clearing states

At the input to a clearing block, the following three cases suffice:
\[
a\ne0,\qquad a=0\text{ and }b/c<0,\qquad
a=b=0\text{ and }x_2/c>0.
\]
Let \(\ell\) be the valuation of \(X\), respectively \(0,1,2\).
Apply the normalized exterior matrix of \(B\in\mathcal C\). Its
second and third columns start in degrees at least three and four.
After division by \(t^\ell\) its first constant is nonzero from the
first column and its third coordinate is polynomial. The exterior
scale of this block is at least three, so it has strict drop.

Write \(U_d\) for a state with \(a=c\ne0\) and \(k-b=da\), and
\(V_d\) for \(a\ne0,c=0,k=da\). Before applying the extra \(F^k\),
the block gives the following states and second-order information.
In the table, \(\xi\) is the first leading input coefficient
\([t^\ell]X\) and \(C\) is the second input constant.

| Block \(B\) | State | Additional coefficients |
| --- | --- | --- |
| \(M^3\) | \(U_1\) | \((b+e+x_2-y_2)/a=-1\) |
| \(HM,HM^2,HM^3\) | \(U_0\) | \(e=0\), \((x_2-y_2)/a\ge1\) |
| \(QM\), \(\ell\le1\) | \(V_1\) | \((b+e-y_2)/a\ge1\) |
| \(QM\), \(\ell=2\) | \(V_d\), \(d=1+C/\xi>1\) | |
| \(QM^2,QM^3\) | \(V_1\) | \((b+e-y_2)/a=1\) |
| \(JM,JM^2\) | \(V_0\) | \(y_2=e\), \([t^3](Y-t^2Z)/(-a)\le0\) |

For \(M^3\), the first-column coefficient of \(D\) at one is
\(-1\) times its first constant. Thus the dependence on the next
coefficient of \(X\) cancels in \(b+e+x_2-y_2\). The second-column
entries of the first two rows agree at degree four, so even for
\(\ell=2\) they do not affect that difference. For \(HM^i\), the
first-column leading coefficient of \(D\) is at degree two and equals
the first-column constant. The only correction at \(\ell=2\) is for
\(HM\), where the displayed ratio increases by \(C/\xi>0\).

For \(QM^i\), the coefficient of the second row's first column at
degree one equals its first constant. The dependence on the next
coefficient of \(X\) again cancels in \(b+e-y_2\). Only \(QM\)
has a contribution from the second input in this jet when \(\ell=1\),
increasing the ratio by \(-C/\xi>0\). At \(\ell=2\) this entry instead
contributes \(C\) to the first derivative of the second output.
For \(JM\), the row \(Y-t^2Z\) has no first-column entry and its
second and third columns start in degrees five and seven, with leading
second-column coefficient minus one. Thus it has no degree-two output,
and its degree-three coefficient can be \(-C\) only when \(\ell=2\).
Then \(-a=\xi\) and \(-C/\xi<0\). For \(JM^2\) that row has no output
through degree three.

The dressing \(F^k\) keeps \(a\ne0\) and drops one per step. One
step on \(V_d\) gives \(U_1\) with \((b+e+x_2-y_2)/a=d-1\ge-1\).
One step on \(U_d\) gives \(U_0\) with \((e+x_2-y_2)/a=d\ge0\).
Further steps remain in \(U_0\). These formulas follow from
\(D(Fv)=tD+t^4(1+t)Z\) and the first linear coefficient of \(F\).
Consequently every dressed clearing state has \(d=0,1\) or \(d>1\),
with the following bounds wherever the indicated type occurs:
\[
\begin{array}{c|c}
U_0&(e+x_2-y_2)/a\ge0\\
U_1&(b+e+x_2-y_2)/a\ge-1\\
V_0&(e-y_2)/a=0\\
V_1&(b+e-y_2)/a\ge1 .
\end{array}
\]

## Across one bare larger positive turn

Between clearing steps the operations have the form \(P^i F^h P^n\)
in written order, where \(h=1\) or \(2\), or there is just a power
of \(P\). The latter case follows from the leading and linear
calculation in the reset proof. In fact from \(U_d\) or \(V_d\) the
first constant of \(P^n\) is zero only at \(n=3j+r\), where \(r=2\)
for \(U_d\) and \(r=1\) for \(V_d\). Then \(b/c=-(j+1+d)\).
This calculation holds for every rational \(d\), by the same first
jet matrix for \(P^3\).

If the first constant before \(F^h\) is nonzero, the ratio \(c/a\) is
zero or one. Hence \(F^h\) gives \(U_0\) or \(U_1\), whose subsequent
\(P\) run meets the clearing criterion. Otherwise put
\(m=-b/c=j+1+d\). The table ensures \(m=1\) or \(m\ge2\).
For \(m\ge2\), one \(F\) gives pair \(((m-1)c,mc)\), and every
\(P\) rotation of that pair has nonzero first constant. Two \(F\)'s
give \(U_{-1/(m-1)}\). If \(m>2\), the first derivatives at subsequent
\(P\) collisions again have negative ratio to the second constant.

When \(m=2\) and \(h=2\), the only collision with vanishing derivative
after the bare turn uses exactly two subsequent \(P\)'s. The coefficient
calculation in this case gives the following ratios \(x_2/c\) after
the entire intervening product, with the expressions in terms of the
dressed clearing state at its input:
\[
\begin{array}{c|c|c}
\text{input}& n & x_2/c\text{ at output}\\
U_0&5&3+(e+x_2-y_2)/a\\
U_1&2&3+(b+e+x_2-y_2)/a\\
V_0&4&3+(e-y_2)/a\\
V_1&1&1+(b+e-y_2)/a .
\end{array}
\]
Each ratio is positive by the clearing bounds. The two-loss input
to the next reset is therefore covered.

For \(m=1\), the first constant before \(F^h\) vanishes and \(b=-c\).
At that point \(L\) has valuation at least two. Its coefficients obey
one of two alternatives: \([t^2]L/c>0\), or \([t^2]L=0\) and
\([t^3]L/c\le0\). For undressed \(V_0\), this follows directly from
the table for \(L(Pv)=Y-t^2Z\). For a dressed \(U_0\), use
\(L(P^2v)=(t-1)D-t^2Z\) and the exact formula for \(F^k\).
If the underlying block gives \(U_0\), its \(D\) starts in degree
two with coefficient a positive multiple of \(a\) and its \(Z\)
has zero constant. The leading degree of \(L(P^2F^k v)\) is then
\(k+2\). An underlying \(U_1\) needs \(k\ge1\) and starts with
\(D=-at+O(t^2)\), giving leading degree \(k+1\). An underlying
\(V_d\) needs \(k\ge2\) and starts with \(D=a+O(t)\), giving
leading degree \(k\). In each case the coefficient at that degree
\(s\) has positive ratio to \(c\) after multiplication by \((-1)^s\),
since \(c=(-1)^{k+1}a\). This proves both alternatives.

One \(F\) at \(m=1\) gives pair \((0,c)\) and ratio
\(b'/c=-1-[t^2]L/c\le-1\). If this is strictly less than minus one,
a second \(F\) produces a pair whose entries and difference are
nonzero. Otherwise the second \(F\) gives pair \((0,c)\) and ratio
\(b''/c=-1+[t^3]L/c\le-1\). For a pair \((0,c)\), subsequent
\(P\) runs can have zero first constant only after \(3j\) steps,
and then the derivative ratio becomes \(b/c-j\), still negative.
This completes the clearing criterion in all cases.

## Arbitrary magnitude with the first seven clearing blocks

The preceding proof for a nonzero first constant before \(F^h\)
works for all \(h\). In the case \(m\ge2\), a third \(F\) returns
the \(U_{-1/(m-1)}\) state to \(U_0\) and further steps preserve
the type. Thus only \(m=1\) needs additional analysis. With the
two \(J\) clearing blocks omitted, the \(m=1\) state comes from
\(P^2\) applied to a dressed \(U_0\).

Write \(s\) for the leading degree of \(L\) after that \(P^2\) and
\(R=(-1)^s[t^s]L/c\). The computation of the leading degree above
gives \(R\ge1\). For an underlying \(U_0\) block, this is its ratio
\((x_2-y_2)/a\ge1\). For an underlying \(U_1\) or \(V_d\), it is one.
For \(h<s\) the successive \(F\)'s give pair \((0,c)\) and
derivative ratio \(-1\), except at \(h=s-1\) where it is
\(-1-R\). This follows from \(L(Fv)=-L(v)\) and one division
by \(t\) at each of those steps. At \(h=s\) the pair becomes
\((Rc,(R+1)c)\). One further \(F\) gives \(U_{-1/R}\), and a
second one restores \(U_0\).

The only new case with a zero first derivative before clearing is
\(h=s+1\), \(R=1\), followed by exactly two \(P\)'s. The output
second constant then equals the original \(c\) just before the
large dressing \(F^{s+1}\). For input \(U_{-1}\) the first quadratic
coefficient of \(P^2\) is \(b-e-(x_2-y_2)\). From the exact formulas
for \(F^{s+1}\), after division by \(t^s\) the third constant is zero,
the quadratic coefficient of \(D\) is the initial \(b-k\), and the
new first derivative is \((-1)^{s+1}[t^{s+1}]L+c\). Thus the
quadratic coefficient after the final \(P^2\) is
\[
2c+k+(-1)^{s+1}[t^{s+1}]L,
\]
with \(k\) taken just before the large dressing.

Put \(D_i=[t^i]D\) in the underlying clearing state, prior to its
extra \(F^k\). Using \(L(P^2v)=(t-1)D-t^2Z\) gives the output
quadratic-to-second-constant ratios in the three underlying types:
\[
\begin{array}{c|c}
U_0&2+(b-D_3)/a\\
U_1&2+(b+D_2)/a\\
V_d&1+d .
\end{array}
\]
For example, for underlying \(U_0\) with \(R=1\), \(s=k+2\),
\([t^{s+1}]L=a-D_3\), and the first derivative of the dressed
\(U_0\) is \((-1)^k b\). For underlying \(U_1\), those quantities
are \(s=k+1\), \(-a-D_2\), and \((-1)^k b\). For underlying
\(V_d\) they are \(s=k\), \(a-D_1\), and \((-1)^k(b-a)\).
At the initial \(P^2\) collision the second coordinate's linear
coefficient is the dressed first constant minus its first linear
coefficient, by direct multiplication.
These substitutions give the three ratios.

The first ratio is at least one. For \(HM,HM^2,HM^3\) the first-column
coefficients give \((b-D_3)/a=-1\) before contributions from the
other columns. Their contributions vanish for \(HM^2,HM^3\).
For \(HM\) with \(R=1\) one has \(\ell\le1\), and the only possible
correction to \((b-D_3)/a\) is \(C/a>0\) at \(\ell=1\).
The second ratio is one by the \(M^3\) coefficients, since its
third constant is zero. The third ratio is at least one.
The clearing criterion therefore holds for arbitrary \(h\) in this
range as well.

Rotate a cyclic product with a clearing factor so that one acts
first, and start from \((1,0,0)\). Each clearing step yields a strictly
positive drop and the positive turns never increase valuation.
Thus the result differs from the seed, proving nonidentity. The
scope and the valuation argument are paper deductions. The coefficient
replay below uses exact Laurent arithmetic, including the exceptional
quadratic coefficients on independent input jets.

~~~sh
python3 -B notes/exterior-bare-turns.py
~~~
