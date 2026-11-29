# Leading pairs at weighted turn collisions

Use the Laurent matrices \(H,T\) in the folding frame, with
\(Q=H^2T\) and \(M=H^2T^{-1}\).
[Folding frame and signed turn transfer](free-group-ping-pong.md)

Let
\[
\mathcal D=\{M^3,H^2M^2,H^2M,H\},\qquad
\mathcal B=\mathcal D\cup\{QM,QM^2\}.
\]
Every nonempty matrix product of factors from \(\mathcal B\) and
from the family \(QU\) has nonidentity matrix. Here \(U\) can be
any word in \(\mathcal D\) containing a factor other than \(H\).
A single further factor \(Q\) is also allowed at the right end of
the entire product, where it acts first. By cyclic conjugacy that
factor can be placed at any block boundary of a cyclic word.
The generating family can also include \(A Q (QM^2)\) for any
\(A\in\mathcal B\cup\{Q\}\).

In particular, the factors \(QM^2\) and \(H^hQM^2\) can be used
with arbitrary \(h\ge0\). The same proof permits arbitrary extra
powers of \(H\) ahead of the other factors in \(\mathcal B\).
The signed turn transfer applies the result to cyclically alternating
folding syllables when their turn list admits the stated factorization.

## Polynomial normalization

Use coordinates \((x,v,r)=(x,z/t^2,(y-z)/t^3)\) for the original
column \((x,y,z)\). Call a polynomial column admissible when at
least one of its first two constants is nonzero. Write the start
of an admissible column as
\[
x=a+bt+\alpha t^2+O(t^3),\qquad v=c+kt+O(t^2),\qquad r=e+O(t).
\]
Take the seed \((1,1,0)\). The weighted matrices of
\[
t^3 M^3,\quad t^3H^2M^2,\quad t^3H^2M,\quad tH,
\quad t^3QM,\quad t^3QM^2,\quad t^2Q
\]
are polynomial. Denote them in order by \(W,R,N,Y,V,S,P\).
After an operation, divide the polynomial column by its common
lowest power \(t^\ell\). If the operation's indicated scale was
\(t^s\), the drop in the valuation of the unscaled column is
\(s-\ell\).

The matrices \(W,R\) take the leading pair to \((a,c+a)\) and
\((c,-a)\), respectively. Both preserve admissibility without loss,
and in each case the second and third constants agree.

The operator \(Y\) has rows
\[
(-1,t^3,t^4),\quad (0,t-t^2,t^2),\quad (0,t,0).
\]
It gives leading pair \((-a,0)\) if \(a\ne0\). If \(a=0\), the
common loss is one and the second and third new constants are \(c\ne0\).
Thus its drop is nonnegative and its last two constants always agree.

For \(N\), the constant output is \((-a,0,0)\). If \(a=0\), the
coefficient at one is \((-b-c,0,0)\). If this vanishes, then
\(b=-c\ne0\), and the second and third coefficients at two are both
\(b\). Thus the loss is at most two, the last two new constants
agree, and the drop is at least one.

For \(S\), the constant in each row is \(-a-c\). If this vanishes,
the difference of the second and first linear coefficients is
\(a\ne0\). Thus the loss is at most one and the drop is at least two.

For \(V\), the constant in each row is \(a\). If \(a=0\), the
linear coefficient in each row is \(b+c\), and the three quadratic
coefficients are equal. When these lower coefficients vanish,
\(b=-c\ne0\), and the difference of the second and first coefficients
at three is \(-b\). Thus the loss is at most three and the drop is
nonnegative. In every case for \(W,R,N,Y,V,S\), one of the first two
coordinates leads after division. The first such factor applied to
the seed has positive drop.

## Applying a standalone positive square

The first row of \(P\) starts with coefficients
\((-1,0,0),(1,0,0),(-1,1,0)\). If the output is \((x',v',r')\),
the exact differences are
\[
v'-x'=-t^3r-t^4v,\qquad r'-v'=t^2x+t^3v.
\]
Assume the input is admissible and \(e=c\). If \(a\ne0\), the
first output constant is nonzero. If \(a=0\), all three rows
agree through degree two. Their first and second coefficients are
\(-b\) and \(c-\alpha+b\). If these both vanish, then \(c\ne0\)
and the coefficient at degree three of \(v'-x'\) is \(-c\ne0\).
Thus \(P\) preserves admissibility with loss at most three whenever
\(e=c\), and the drop can be as small as minus one.

If a factor \(QU\) acts, the last polynomial operation in \(U\) gives
\(e=c\). The drop through \(U\) is at least one, so \(P\) leaves a
nonnegative total drop for \(QU\). If \(U\) includes \(M^3\) or
\(H^2M^2\), its drop is at least three and the full drop is positive.
Otherwise \(U\) only uses \(H,H^2M\). From the seed both of those
keep the first constant nonzero and have positive drop, so \(QU\)
also drops strictly as the first factor. An unpaired \(Q\) from the
seed has drop two directly.

## A positive square after a collision

The remaining case for \(P\) is an input with \(a=e=0\) and \(c\ne0\).
This can occur immediately after a collision of \(S\). At such a
collision, before division the difference of the third and first rows
vanishes through degree one. Its coefficient at two is \(2a+c=a\),
where \(a,c\) are the input constants with \(c=-a\). The second and
first output constants after division differ by \(a\). Consequently,
if the first output constant vanishes, the normalized output has
\(a=e=0\), \(c\ne0\), and \([t](r-x)=c\) in the new coordinates.

Apply \(P\) to this output. For loss at most two, all three leading
coefficients agree and are nonzero. To have a loss of at least three
the input first derivative is zero and \(\alpha=c\). At degree three
the first two rows agree because \(e=0\). If their common coefficient
is nonzero, the output is admissible. Otherwise the third coefficient
at degree three is \(c\ne0\) by \(r'-v'=t^2x+t^3v\). After division
the output then has first two constants zero and third constant \(E=c\).
The difference between its first and second linear terms is \(2E\),
by \(x'-v'=t^3r+t^4v\) and the input equation \([t](r-x)=c\).

For any column having constants \((0,0,E)\) and first two linear terms
\(b,k\) with \(b-k=2E\ne0\), a single basic matrix or \(P\) recovers
an admissible column. Write \(\alpha=[t^2]x\) for this column.

- \(W,R\) apply the invertible leading maps to \((b,k)\) at degree one.
- \(Y\) has a nonzero first linear term if \(b\ne0\). Otherwise the
  second coefficient at degree two is \(k+E=-E\ne0\).
- \(S\) has common linear term \(-b-k\). If this is zero, then
  \(b=E\ne0\) and the second and first coefficients differ by \(b\)
  at degree two.
- \(N\) has first linear term \(-b\). If \(b=0\), its first quadratic
  term is \(-\alpha-k\) and the other two quadratic terms are zero.
  If these vanish, the second coefficient at three is
  \(\alpha=-k=2E\ne0\).
- \(V\) has common linear term \(b\). If \(b=0\), its quadratic
  term is \(\alpha+k\) and all three cubic terms still agree.
  When these terms vanish, the second and first coefficients at
  degree four differ by \(-\alpha=k\ne0\).
- \(P\) has common linear term \(-b\). If \(b=0\), the quadratic
  term is \(-\alpha\). If that also vanishes, its second and first
  coefficients differ by \(-E\) at degree three.

In this recovery step the drop is at least minus one. The preceding
\(S\) had drop at least two and \(P\) at least minus one. The three
steps therefore have nonnegative total drop and restore admissibility.
If \(P\) already gives an admissible output, its first constant is
nonzero, so every allowed next step including \(P\) has nonnegative
drop. From the seed the \(S\) step has no collision and the three steps
have strictly positive total drop. This proves the additional claim
for \(A Q (QM^2)\).

Every allowed product therefore lowers the valuation of the seed.
This proves the paper nonidentity result. The checker reproduces the
necessary coefficients from the Artin folding matrices and the change
to the weighted basis. It also attains the loss bounds for \(V,S,N,P\)
on explicit polynomial inputs, checks all seven recovery steps on a
column produced by \(PS\), and checks a product mixing the two types
of positive resets.

The generic Lean lemmas turn the coefficient criterion into exact
polynomial division and compose the resulting controls. The independent
kernel checker passes for these lemmas, with only the permitted axioms.
The instantiation of the
matrix controls above uses the paper argument and exact coefficient replay.
[Lean valuation lemmas](../Proofs/WeightedTurnValuation.lean)

~~~sh
python3 -B notes/weighted-turn-collisions.py
lake build +Proofs.WeightedTurnValuation
ulimit -s unlimited
lake env leanchecker Proofs.WeightedTurnValuation
~~~
