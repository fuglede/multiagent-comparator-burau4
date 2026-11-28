# Laurent span constraints on six-edge cycles

In the [integral Laurent orbit frame](fold-hnn-orbit.md), write
\(s=t+t^{-1}\), \(p=s-1\), \(Q=1-t\), and \(N(f)=f\bar f\), where the
bar sends \(t\) to \(t^{-1}\). The Hermitian form is
\(J=\operatorname{diag}(1,1,s)\) over \(R=\mathbb Z[t^{\pm1}]\).

Each orbit line has an integral representative of norm one. The
reference edge has coordinate lines \(e_1,e_2\), so a Laurent isometry
transports the coordinate frame to any edge. Swapping its first two
vectors allows either orientation. Start a five-edge path with such
a basis \((v_0,v_1,n_1)\). At the \(i\)-th internal vertex, expand
the next norm-one vector in the current frame. Its coefficient on
\(v_i\) vanishes by orthogonality. Thus
\[
 v_{i+1}=d_i v_{i-1}+q_i n_i,\qquad
 N(d_i)+sN(q_i)=1.
\]
For a nonbacktracking path \(q_i\ne0\), since its vanishing would make
the line of \(v_{i+1}\) coincide with the line of \(v_{i-1}\).

Set \(n_{i+1}=-s\bar q_i v_{i-1}+\bar d_i n_i\).
The transition to \((v_i,v_{i+1},n_{i+1})\) has determinant \(-1\)
by the norm equation and preserves \(J\). It therefore gives another
integral basis for the next step. The first-axis pairing of
\(v_5\) with \(v_0\) is the first entry of the second column in
the product of four transition matrices. Expanding it and
canceling \(-s\) gives the closing equation
\[
 d_4 q_2\bar q_1+q_4\bar q_3d_1+q_4\bar d_3\bar d_2\bar q_1=0. \tag{1}
\]

The span of a turn is independent of the choice of integral edge
frame. Two norm-one representatives \(v,v'\) of the same line
differ by the Laurent unit \(\langle v,v'\rangle_J\) of norm one.
The last vector of the edge frame generates the common orthogonal
complement in the lattice, so it also changes by a unit. Consequently
\(q_i\) changes only by a Laurent unit. For the reverse turn one
can use \((v_{i+1},v_i,n_{i+1})\), in which the transverse coefficient
of \(v_{i-1}\) is \(-q_i\).

## Minimal Laurent span of a turn

For a nonzero Laurent polynomial its span is the difference between
its largest and smallest exponents. The norm equation at \(t=1\)
gives \(q_i(1)=0\) and \(d_i(1)=\pm1\), so every span of \(q_i\)
is at least one. If its span equals one, then up to a Laurent unit
it has the form \(aQ\) for a nonzero integer \(a\). The norm equation
then gives \(N(d_i)=1-a^2s(2-s)\), so \(d_i\) has span two.
Write its consecutive coefficients as \(c,e,f\). Matching coefficients
gives
\[
 cf=a^2,\qquad e(c+f)=-2a^2,\qquad c^2+e^2+f^2=1+2a^2.
\]
The second equation gives \(e\ne0\). The other two give
\((c-f)^2+e^2=1\), so \(c=f\) and \(e=\pm1\). Substitution
then gives \(e=-c\) and \(a^2=1\). Thus a
span-one turn has \(q_i\) associated to \(Q\) and \(d_i\) associated
to \(p\), where associates differ by multiplication by \(\pm t^k\).

## Three minimal turns cannot close

Suppose first that the only possibly nonminimal turn is in position 2.
Factor \(p\bar Q\) from (1). Each of the other three turns has its two
coordinates associated to \(p,Q\), so the resulting equation is
\(q_2=Q\xi(\bar d_2+r)\) for Laurent units \(\xi,r\). In position 3
the same argument factors \(pQ\) and gives
\(\bar q_3=\bar Q\xi(\bar d_3+r)\). In either case, writing \(d\)
for the corresponding conjugated diagonal coordinate and
\(D=sN(Q)=s(2-s)\), we get
\[
 N(d)+D N(d+r)=1,\qquad N(r)=1.
\]
Completing the norm gives \(N((1+D)d+Dr)=1\). The constant term
of a Laurent norm is the sum of the squares of the integer
coefficients. Therefore \((1+D)d+Dr=\eta\) is a signed Laurent
monomial. It follows that \(1+D\) divides \(\eta+r\), another sum
of signed monomials. But \(1+D=1+2s-s^2\) has a root with \(s=1+\sqrt2>2\),
which lifts to a real \(t>1\). A nonzero sum of signed Laurent
monomials cannot vanish at such a value. Hence \(\eta=-r\), so
\(d=-r\) and the possibly nonminimal off-axis coordinate is zero,
contradicting nonbacktracking.

If the exceptional turn is in position 1, equation (1) gives
\(\bar q_1\mid q_4\bar q_3d_1\). The norm identity gives the unit
ideal \((d_1,\bar q_1)=R\), so \(\bar q_1\mid q_4\bar q_3\).
The latter product is associated to \(Q^2\). Nonzero vanishing at
\(t=1\) and unique factorization imply that \(q_1\) is associated
to \(Q\) or \(Q^2\). The first case has already been excluded.
In the second case the norm condition gives \(N(d_1)=1-s(2-s)^2\).
At a unit-circle value with \(s=2/3\), this is \(1-32/27<0\),
contradicting the fact that a norm is an absolute square there.
Position 4 follows by the same divisibility argument with
\(q_4\mid q_2\bar q_1\).

This forces at least two nonminimal turns among the four internal
turns of any five-edge path closed by an orthogonal edge.

## There is no span-two turn

If the span of \(q\) equals two, scale it by a Laurent unit to
\(Q(a-ct)\) with nonzero integers \(a,c\). For any unit-circle value
at which \(s>0\), the norm equation gives \(s(2-s)N(a-ct)\le1\).
At a primitive sixth root, \(s=1\), so \(a^2+c^2-ac\le1\).
Twice its left side is \(a^2+c^2+(a-c)^2\). Both coefficients
are nonzero, so \(a=c=\pm1\). This would make
\(q\) associated to \(Q^2\), which fails the positivity test above.

## Classification of span-three turns

A span-three \(q\) is associated to \(Q r(t)\), where \(r\) has
degree two and nonzero constant coefficient. After sign scaling
we can write \(r=c t p+A+B t\) with \(c>0\) an integer. At \(s=1\),
\(m=A^2+AB+B^2\le1\). At each of \(s=1/2,3/2\), we have
\(N(r)\le4/3\) since \(s(2-s)=3/4\). Adding these two bounds gives
\[
 c^2/2+2m+cA/2\le 8/3.
\]
Indeed \(N(r)=c^2p^2+A^2+B^2+ABs+cp(As+2B)\).

If \(m=1\), then \(|A|\le1\) and \(c^2+cA\le4/3\), giving \(c=1\).
It follows that \(A\le0\), and \(A=-1\) would make the constant
coefficient of \(r\) zero. Thus \(A=0\), \(B=\pm1\), and
\(r=t(p\pm1)\). The value of \(s(2-s)N(r)\) is \(27/16>1\)
at one of \(s=1/2,3/2\), a contradiction.

If \(m=0\), then \(A=B=0\) and \(c\in\{1,2\}\). For \(c=1\),
the norm of \(d\) would be \(1-p^2+p^4\). Its coefficients at
exponents 4, 3, and 0 are \(1,-4,17\). Here \(d\) has span four,
so its extreme coefficients are both \(1\) after sign scaling.
Call its three intermediate coefficients \(x,y,z\). They would give
\(x+z=-4\) and \(x^2+y^2+z^2=15\). Only \(x=z=-2\) or
\(\{x,z\}=\{-1,-3\}\) can satisfy the two-square bound, but they
require \(y^2=7\) or \(y^2=5\), neither an integer square.

For \(c=2\), the norm is \((1-2p^2)^2\). Put \(L=1-2p^2\).
All its roots satisfy \(s=1\pm1/\sqrt2\) and hence lie on the unit
circle in the \(t\) variable. Because complex conjugation preserves
each rational irreducible factor and sends each such root to its
reciprocal, every irreducible factor is reciprocal up to units.
Unique factorization and the primitive coefficients of \(L\) imply
that \(N(d)=L^2\) forces \(d\) associated to \(L\). Thus a
span-three turn has \(q\sim 2pQ\) and \(d\sim L\). These two
coordinates do satisfy the norm equation.

## Four turns of span at most three cannot close

Write type 0 for \((q,d)\sim(Q,p)\) and type 1 for
\((q,d)\sim(2pQ,L)\), with independent Laurent unit factors allowed.
After canceling \(Q\bar Q\), the three terms of (1) are the
following products, each multiplied by an arbitrary signed monomial.
Here \(h_0=1,h_1=2p,d_0=p,d_1=L\) and \(e_i\in\{0,1\}\) is the type.
\[
 d_{e_4}h_{e_2}h_{e_1},\qquad h_{e_4}h_{e_3}d_{e_1},\qquad
 h_{e_4}d_{e_3}d_{e_2}h_{e_1}.
\]
Use the exact valuations of the three terms at 2 and at
\(p\), which is associated to the sixth cyclotomic polynomial.
An equation is impossible if either valuation has a unique
minimum. In the type order \((e_1,e_2,e_3,e_4)\), with at least
two 1s, the only remaining patterns are
\(1001,0111,1110,1111\). Patterns with at most one 1 were excluded
in the three-minimal-turn argument.

In pattern \(1001\), the three products are \(2pL,2pL,4p^4\).
Vanishing would imply \(L\mid2p^3\). In \(0111\), they are
\(2pL,4p^3,2pL^2\), so vanishing would imply \(L\mid2p^2\).
The pattern \(1110\) is the same with the first and second terms
exchanged. These divisibilities are impossible because \(L\) is
a nonunit and is relatively prime to 2 and \(p\), by \(L=1-2p^2\).
For \(1111\), the three products are \(4p^2L,4p^2L,4p^2L^2\).
Canceling their common factor would express one monomial multiple
of \(L\) as a sum of two signed monomials. Its support has five
terms, so this is impossible.

## Bounds on all six turns

The arguments above apply to the four internal turns in every
five-edge path closed by an orthogonal edge. Thus in a six-cycle
any four consecutive turns contain at least two of span at least
three, with at least one of span at least four.

Number the six turns modulo six and sum the bounds for the windows
starting at positions 0, 2, and 4. Each turn belongs to exactly two
of these windows. Hence the cycle has at least three turns of span
at least three and at least two of span at least four. If there are
exactly three turns of span at least three, they alternate with the
other three. An adjacent pair of marked turns would leave at most
one marked turn in the complementary window. By the same argument,
if there are exactly two turns of span at least four, they are
nonadjacent.

## Specialization at a primitive sixth root

Take \(t=\zeta=\exp(\pi i/3)\), so \(s=1\) and \(p=0\).
The evaluated coordinates \(d_i,q_i\) lie in \(\mathbb Z[\zeta]\).
The complex norm of \(a+b\zeta\) is the nonnegative integer
\(a^2+ab+b^2\). Hence the two specialized norms sum to one
only when one coordinate vanishes and the other has norm one.
The turn matrix is then monomial. If \(q_i(\zeta)=0\), its column
permutation is the transposition \(a=(1\,2)\). If \(q_i(\zeta)\ne0\),
the permutation is the three-cycle \(b=(1\,2\,3)\).

Choose the six norm-one representatives periodically. After six
turns the transported frame again has its original first two
vectors and its third vector generates the same orthogonal
complement. The product of the six turn matrices is therefore
diagonal and has trivial specialized permutation.

Suppose exactly three turns have span at least three. The three
span-one turns alternate with them and all specialize to \(b\).
Any occurrences of \(a\) must lie in the other three positions.
Their number is even by the sign of the product, so it is zero or
two. In the latter case, cyclically rotate the product to
\(a b^m a b^{4-m}\). It equals \(b^{4-2m}\) since
\(a b a=b^{-1}\). The two transpositions occupy positions of the
same parity, so \(m=1\) or \(m=3\). Neither gives the identity.
Thus all six turn coefficients \(q_i(\zeta)\) are nonzero. In
particular the three turns of span at least three all have span
at least four, since every span-three coefficient is divisible by
\(p\).

It follows that the sum of the six spans is at least fifteen.
When exactly three turns have span at least three, the three other
spans are one and the three larger spans are at least four.
With at least four turns of span at least three, the earlier
bound of two turns of span at least four already gives total
span at least sixteen.

## Verification

[Lean](../Proofs/LowSpanCycles.lean) checks the turn determinant and
form, the three-term closing equation, and completion of the norm.
It also checks the counting implications for cyclic windows and the
permutation obstruction at alternating positions. The span
classification and the exclusions using norms, evaluations, and
valuations are paper deductions.

```sh
lake build Proofs.LowSpanCycles
lake env leanchecker Proofs.LowSpanCycles
python3 -B notes/fold-low-span-cycles.py
```

The Python replay checks the indicated coefficient comparisons and
the finite valuation table.
