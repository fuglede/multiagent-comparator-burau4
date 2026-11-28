# Weighted detection with two-loss resets

[Task](../tasks/weighted-extended-resets.md)

Write $H$ for the first Laurent folding matrix in the simultaneous basis
of [the checked Laurent basis change](../Proofs/PingPongConventions.lean), and $T$ for the quarter turn. Let
$Q=H^2T$ and $M=H^2T^{-1}$. The following statement extends the
four-macro weighted detection argument.

**Every nonempty product of matrices from**
$$\{M^3,H^2M^2\}\ \cup\
\{H^hQ,H^hQM,H^{h+2}M:h\geq0\}$$
**is nonidentity over the integral Laurent ring.**

The powers on the left of $Q,QM$ give arbitrary magnitudes at least two
for those positive turns. The negative turn in $H^{h+2}M$ can have any
magnitude at least four. These are statements about allowed
factorizations into consecutive blocks. A cyclically alternating
syllable word with such a factorization is detected by the signed-block
transfer, including the return to the first frame. For example,
$Q(H^2M^2)(H^2Q)$ has the cyclic turn sequence $+,-,-,+$ with magnitudes
$2,4,2,4$. The successive normalized matrices in action order include
a reset losing two powers, as computed below.

## Polynomial coordinates and the estimate

Use coordinates $(x,v,r)=(x,z/t^2,(y-z)/t^3)$ in the original column
$(x,y,z)$. In these coordinates let $W,R,P,V,N,Y$ denote the matrices
of the six Laurent operations
$$t^3M^3,\quad t^3H^2M^2,\quad t^2Q,\quad t^3QM,\quad
t^3H^2M,\quad tH,$$
respectively. Each is polynomial. Write
$$x=a+bt+\alpha t^2+O(t^3),\qquad
v=c+kt+qt^2+O(t^3),\qquad r=e+O(t),$$
so $O(t^n)$ denotes a multiple of $t^n$ in the polynomial ring.
Put $I=2(ak-cb)-c^2$.

At the start and after each full reset we maintain the following
conditions.

- $a\ne0$ and $I\leq0$.
- If $c=0$, then $e=0$.
- If $I=0$, then $c=k=e=0$ and $aq\geq0$.

The starting column in these coordinates is $(1,1,0)$.
Since $W$ and $R$ need not return to these conditions, analyze their
runs between resets.

The jets of $W$ and $R$ are
$$
\begin{aligned}
 W(a,c,b,k)&=(a,c+a,b-2a,k-c+b-3a),\
 R(a,c,b,k)&=(c,-a,k-c,a-b-c).
\end{aligned}
$$
Both constant output rows for $v$ and $r$ agree. The first pair stays
nonzero and its gcd $g>0$ stays fixed. The energy drops by $3a^2$ under
$W$ and by $a^2+c^2$ under $R$. If the first coordinate constant $a$ at
the end of the run is zero, the run used $R$ at least once and thus
spent at least $g^2$. Then $c=\pm g$ and
$$-2cb-c^2=I\leq-g^2,$$
so $cb\geq0$.

In the boundary case $a=b=0$, equality forces the run to start with
$I=0$ and contain exactly one $R$. Any $W$ before this $R$ would
spend at least $3g^2$, since before $R$ the first constant remains
nonzero. Thus the run is $W^jR$ in matrix order for some $j\geq0$.
If the reset input to this run has $a=a_0\ne0$, the boundary
conditions give $c=k=e=0$ and $a_0q\geq0$. The $R$ step makes
$c=-a_0$, $a=b=0$, and $\alpha=q$. Each $W$ then preserves
$a=b=0$ and $c$ and sends $\alpha$ to $\alpha-c$.
In particular, just before the next reset,
$$a=b=0\quad\Longrightarrow\quad
 c\ne0,\quad \alpha c\leq0,\quad e=c.$$

## Returning to the reset conditions

Apply $P$, $V$, or $N$ and divide all three coordinates by
$t^\ell$ where $\ell$ is the common loss specified below.
Use primes for the resulting coefficients.

- **$P$.** If $a\ne0$, take $\ell=0$ and $a'=c'=-a$.
  If $a=0$ and $b\ne0$, all three constants vanish. Take $\ell=1$
  and $a'=c'=-b$. The output difference $v_{\rm out}-x_{\rm out}$
  before division is exactly $-t^3r-t^4v$, so in both cases
  $k'=b'$ and $I'=-(a')^2$. If $a=b=0$, all three coordinates
  have zero constant and linear terms. Take $\ell=2$.
  The first quadratic coefficient is $a'=c'=c-\alpha$ and
  $k'-b'=-e=-c$. Here $a'c>0$ by the boundary estimate, hence
  $I'=-2a'c-(a')^2<0$.
- **$V$.** If $a\ne0$, take $\ell=0$ and $a'=c'=a$.
  If $a=0$, all three constants vanish. Take $\ell=1$ and
  $a'=c'=b+c\ne0$ because $cb\geq0$ and $c\ne0$.
  The first two linear coefficients agree before division.
  Their quadratic difference is $-a$, which vanishes in the loss case.
  Thus $k'=b'$ and $I'=-(a')^2$ in both cases.
- **$N$.** If $a\ne0$, take $\ell=0$. The output jets are
  $(-a,0,a-b-c,a)$, and $e'=0$, so $I'=-2a^2$.
  If $a=0$, all three constants vanish. Take $\ell=1$. Then
  $a'=-(b+c)\ne0$, $c'=e'=0$ and $k'=b$. In particular,
  $I'=-2b(b+c)\leq0$. Equality holds only when $b=0$ and then
  $q'=\alpha-c$ by the cubic coefficient of the middle row.
  The boundary estimate $\alpha c\leq0$ gives
  $a'q'=(-c)(\alpha-c)>0$.

Every base reset gives either $c'=a'$ or $c'=0$, with $e'=0$
in the latter case. Any number of additional $Y$ steps can follow that
reset with no more common loss. For a $Y$ input with $a\ne0$, the output
has $a'=-a$ and $c'=e'=0$, with $k'=c$ and $q'=k-c+e$.
If $c=a$ then $I'=2(-a)c=-2a^2<0$. If $c=e=0$ then $I'=0$ and
$a'q'=(-a)k=-I/2\geq0$. This proves the claimed reset conditions
also for the operations $Y^hP,Y^hV,Y^hN$.

Each actual unscaled macro weakly decreases the minimum valuation of
the weighted coordinates. In a $W$ or $R$ step the scale is three and the
leading pair stays nonzero. At a $V$ or $N$ reset the scale is at least
three and the loss is at most one. At a $P$ reset the nominal scale is
at least two and the loss is at most two. A $P$ step with net drop
zero is possible only when $a=b=0$, which requires an earlier $R$
since the preceding reset (or seed). Thus every nonempty product
has strictly positive total drop, including a product with no $W,R$
steps. The identity would leave the seed unchanged.

## Exact checks and remaining scope

Run `python3 notes/weighted-extended-resets.py` from the
repository root. The program checks every coefficient used above with
exact integral Laurent arithmetic. It also computes the sequence
$P W^j R Y^2 P$ on the seed for $0\leq j\leq8$. Just before the
leftmost reset, $a=b=0$, $c=e=1$ and $\alpha=-1-j$. The leftmost
normalized reset has zero constant and linear coefficients and
quadratic coefficient $2+j$ in each of its first two coordinates,
as the boundary argument predicts.

The coefficient checks are exact computations. The invariant and
detection argument are a paper proof. The remaining reset family for this argument is $H^hQM^2$.
