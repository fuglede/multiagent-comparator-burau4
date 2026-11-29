# Complementary triple twists and the integral kernel

## Checked reduction to three generators

Write \(X,Y,Z\) for the Artin generators and put \(d=(XY)^3\).
Use \(g_1=ZYX\), \(g_2=ZY\) and \(g_3=Z\). The three
complementary triple twists are \(D_i=g_i^{-1}dg_i\). Their
images after capping the boundary are pushes of the capped point
around the three corresponding meridians. The group calculation
below uses the Artin presentation. [Farb–Margalit, §4.2](https://doi.org/10.23943/princeton/9780691147949.003.0005)

Let \(a=ZX^{-1}\) and \(b=YaY^{-1}\) be the two folding
generators. Write \(z=(ab^{-1}a^{-1}b)d^2\). The Artin relations
give the conjugation action of \(d\) on \(a,b\) and show that
\(z\) commutes with all three \(D_i\). In order, the five words
\[
 D_1D_3^{-1},\quad D_2D_3^{-1},\quad D_3D_1z^{-1},
 \quad D_3D_2z^{-1},\quad D_3^2z^{-1}
\]
have folding coordinates
\[
 ba^{-1}ba,\quad a^{-1}ba^{-2}ba,\quad a^{-1}b^{-2}a,
 \quad a^{-1}b^{-1}ab^{-1}a^2,\quad a^{-1}b^{-1}ab.
\]
These generate the even folding subgroup. For example, writing them
as \(p_1,\ldots,p_5\), the Schreier generators are recovered as
\(a^2=p_1p_4\), \(b^2=p_1p_5\),
\(ab^2a^{-1}=a^2p_3^{-1}a^{-2}\),
\(abab^{-1}=(ab^2a^{-1})a^2p_1^{-1}\), and
\(bab^{-1}a^{-1}=p_1p_2^{-1}a^{-2}\).
Every integral kernel braid is in the derived subgroup of the even
fold. In commutators the \(z\) factors cancel, so every such braid
lies in the derived subgroup of \(\langle D_1,D_2,D_3\rangle\).
[Lean reduction](../Proofs/CappedBoundaryPush.lean)

There is an independent free group certificate. Impose the boundary
relation on the four-meridian Artin action by setting the fourth
meridian equal to \((xyz)^{-1}\) in the free group on \(x,y,z\).
The three twists act by inner automorphisms with conjugators
\(x^{-1}\), \(xy^{-1}x^{-1}\), and \(xyz^{-1}y^{-1}x^{-1}\).
The substitution on the free generators given by these conjugators
inverts each of \(x,xy,xyz\), so it is an involution. The free
group has trivial center. Consequently the three twists themselves
freely generate their subgroup, and the original question is
exactly injectivity of the map on this free basis.
Both modules pass the independent kernel checker. The five
exported reductions and certificates audited use only `propext`,
`Classical.choice`, and `Quot.sound`.
[Lean free group proof](../Proofs/CappedBoundaryPushFree.lean)

## The Laurent row updates

Let \(S=1+t+t^2\), \(D_4=d\) and \(g_4=1\). Put
\(v_4=(1,1+t,S)^{\mathsf T}\), \(v_i=\rho(g_i)^{-1}v_4\),
\(w_i=e_3^{\mathsf T}\rho(g_i)\). Calculation in the original
Artin basis gives
\[
 \rho(D_i)=t^3 I+(1-t)v_iw_i,\qquad
 w_i(v_j)=\begin{cases}S&i=j,\\-t^3&i<j,\\-t^{-1}&i>j.\end{cases}
\]
The first three \(v_i\)'s form a basis over the Laurent field.
In this basis, \(\rho(D_i)=t^3 T_i\), where \(T_i\) replaces
row \(i\) of the identity by diagonal entry \(t^{-3}\), entries
\(t-1\) to the right, and \((t-1)t^{-4}\) to the left.
Equivalently, with \(C_i\) zero outside row \(i\) and having
that row's entries \(w_i(v_j)\),
\[
 T_i^n=I+(t^{-3n}-1) C_i/S.
\]
The normalized matrices \(U_i=tT_i\) have determinant one and
are the identity at one. The off-diagonal entries of \(U_i'(1)\)
are one in row \(i\) and zero elsewhere. Thus for any kernel
word, the signed exponent total of each of its three colors is
zero. On this balanced lattice the products of \(U_i\), \(T_i\),
and the conjugated original Artin matrices agree.

## A restriction on occurrences of each twist

Consider the two remaining colors \(j<k\) after removing color
\(i\). On the corresponding coordinate plane their matrices are
\[
 J=\begin{pmatrix}q&t-1\\0&1\end{pmatrix},\qquad
 K=\begin{pmatrix}1&0\\ (t-1)t^{-4}&q\end{pmatrix},\qquad q=t^{-3}.
\]
Use the valuation \(\nu(t^{-1})=1\) over \(\mathbb Q((t^{-1}))\).
For row slope \(r=x/y\), set \(f=r^{-1}+t^3/S\) and
\(g=r+t^{-1}/S\). Right action by \(J\) multiplies \(f\) by
\(q^{-1}\), and by \(K\) multiplies \(g\) by \(q^{-1}\).
Take the four domains in order \(J,J^{-1},K,K^{-1}\) to be
\(\nu(f)\le-4\), \(\nu(f)\ge0\), \(\nu(g)\le0\), and
\(\nu(g)\ge4\). Their slopes have valuations at least four,
one, at most zero, and three, respectively. The poles are
included in the domains with unbounded absolute value. The four
domains are disjoint, and each letter sends the complement of the
inverse letter's domain into its own. Starting at \(r=t^{-2}\)
proves freeness on these two colors.

The off-diagonal part of row \(i\) of \(C_i\) has slope one
or \(t^{-4}\). Peeling \(K\) from slope one gives \(t^{-4}\),
and peeling \(J\) from \(t^{-4}\) returns to one. Their
backward codes alternate with period two. A word fixing either
slope can only pop some initial letters of its code and then
prepend the remaining letters of the word. The numbers popped and
prepended must have the same parity. If both are positive, the
last letter popped and the first letter prepended yield adjacent
inverse letters in the word. A reduced stabilizer word is therefore
a power of \(JK\) at slope one or \(KJ\) at slope \(t^{-4}\).
These periods multiply the corresponding row by \(t^{-2}\).
Hence the only word fixing the row as a vector is empty.

Suppose an identity word with all three colors has exactly two
occurrences of color \(i\). After cyclic rotation and using the
color balance it reads \(T_i^n W T_i^{-n} V\), with \(n\ne0\)
and \(W,V\) words on the other two colors. Both fix the row
\(e_i^{\mathsf T}\), so the identity forces
\(e_i^{\mathsf T}T_i^n W=e_i^{\mathsf T}T_i^n\). Its transverse
part says that \(W\) fixes the off-diagonal row of \(C_i\),
which forces \(W\) to be empty. Cyclic reduction excludes this.
Balance excludes a single occurrence. Thus every cyclically reduced
nonempty kernel word uses all three colors at least three times.

## The second derivative and nine syllables

Put \(L_i=U_i'(1)\). On the balanced lattice the coefficient
of \((t-1)^2\) in the product is
\[
 \sum_{i<j} A_{ij}[L_i,L_j],\qquad
 A_{ij}=\sum_{r<s\, :\, c_r=i,\, c_s=j} n_rn_s.
\]
Indeed the contributions from one color sum to zero by its signed
balance, and the two orderings of each mixed pair have opposite
coefficients. The three brackets are independent. Their entries
in positions \((1,1),(1,2),(2,1)\) form a minor of determinant
four. Every kernel word must therefore have all three areas zero.
In a two-color projection with four cyclic runs, the area, up to
sign, is the product of one run sum of each color. This gives
a union of two exact linear constraints for arbitrary powers.

At nine syllables all colors occur three times. A projection to
two colors cannot have only two runs, since the four gaps within
the two runs would need four occurrences of the third color. A
four-run projection has nonzero area, since a nonempty proper
subset of three nonzero exponents with total zero has nonzero sum.
Thus all pairs strictly alternate. The nine-syllable pattern is
three repetitions of one triple. Between successive occurrences
of the first color there must be one of each of the others, in
the same order each time.

For exponents \((a,b,-a-b)\) of an earlier color and
\((d,e,-d-e)\) of a later one, the area is \(ad+(a+b)e\).
The last two colors have their vectors in the same one-dimensional
kernel of this form with the first color fixed. They are nonzero
and proportional. Their mutual area is therefore a nonzero multiple
of \(a^2+ab+b^2\) for their vector. This excludes nine syllables.
The occurrence and area arguments are paper proofs.

## Exact replay

The script checks the Artin frame and 192 direct matrix comparisons.
For each cyclic color pattern using all three colors, it fixes the
parities of the exponent variables, solves their signed color
balances, and applies the value and derivative of the full matrix
at minus one. It then applies the four-run area constraints.
For the surviving integer lattices it expands the matrix product
with the denominators \(S\) cleared. A nonzero Laurent term must
share a degree with another term in its residue class. Each
possible coincidence imposes an affine integer equation. Branches
where any specified syllable is always zero are discarded.

The complete search covered two patterns at six syllables, two
at seven, and six at eight, up to cyclic rotation, reversal, and
color relabeling. Cyclic relabeling is diagonal conjugation in
the axes frame. Reversal of the label order replaces \(t\) by
\(t^{-1}\) and negates the exponents. None gave a kernel word.
All exponents in these tests are unrestricted.

~~~sh
lake build +Proofs.CappedBoundaryPushFree
ulimit -s unlimited
lake env leanchecker Proofs.CappedBoundaryPushFree
python3 -B notes/capped-boundary-push.py 6 8
~~~
