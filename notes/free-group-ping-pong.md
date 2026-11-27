# Cubes and short signed syllables in the folding representation

[Task](../tasks/free-group-ping-pong.md)

Write $A=\rho(\sigma_3\sigma_1^{-1})$ and
$B=\rho(\sigma_2\sigma_3\sigma_1^{-1}\sigma_2^{-1})$. These are the
challenge matrices from the split-fold reduction. All vectors below are
columns, and matrix factors act in right-to-left order.

## Changes of basis

For the Witzel–Zaremsky matrices $f,k$, substitute $t=-q$ in the challenge
and use the matrix $P$ with columns
$e_1$, $[q^2/(1+q^2)](1,1-q,-q)^{\mathsf T}$, and $-q e_3$.
Then $A(-q)P=Pf^{-1}$, $B(-q)P=Pk$, and
$\det P=q^3(q-1)/(1+q^2)$. These are exact rational-function identities.
Conjugation and inversion of the first generator transfer their
$m,n\geq3$ result to the challenge. Their Remark 3.5 exhibits a lattice
in the intersection of the two closed projection regions, ruling out
the direct endpoint modification of their proof for squares.
[Witzel–Zaremsky, arXiv:1304.7923v1, §2 and Remark 3.5](https://arxiv.org/abs/1304.7923v1)

For the algebraic proof, use $u=t^{-1}$ and the following simultaneous
change of basis over the integral Laurent ring.

    D = [u 0  0]     H = [-u 1  0]     C = [ 0  0    -u]
        [0 1  0]         [ 0 1  0]         [ 0 -t  t - u]
        [0 1 -1]         [ 0 1 -t]         [-1  0  1 - u]

Here $AD=DH$, $BD=DC$, and $\det D=-u$. Thus $H,C$ are the matrices
called $B,A$ respectively in the algebraic source. Its order-four matrix
$T$ acts by $(x,y,z)\mapsto(-x+y,-x+z,-x)$, with inverse
$(x,y,z)\mapsto(-z,x-z,y-z)$. Matrix multiplication gives
$C=THT^{-1}$ and $H^{-1}=T^2HT^2$. In particular, $C^{-1}=T^3HT^{-3}$.
These identities and the invertible Laurent change of basis survive
coefficient reduction modulo every integer $p>1$.
[Beridze–Bigelow–Traczyk, arXiv:1904.11730v3, equations (1), (2), (5), and (10)](https://arxiv.org/abs/1904.11730v3)

## Paper proof replay

Let $\nu$ be the lowest Laurent exponent with nonzero coefficient,
with $\nu(0)=+\infty$. For a vector with nonzero first coordinate set
$d=\nu(x)$ and $g=\min(\nu(y),\nu(z))-d$. This is the valuation gap that
defines the source's return region when $g\geq2$. For
$H(x,y,z)=(-ux+y,y,y-tz)$, the two transitions can be read off exactly.

- If $g\geq1$, then $T(x,y,z)$ has three coordinates of degree $d$. The
  first application of $H$ lowers the first degree to $d-1$ and leaves
  both others at $d$. Each further application lowers the first degree
  by one and leaves the others at $d$. Thus $H^nT$ gives first degree
  $d-n$ and gap $n$ for $n\geq1$.
- If $g\geq2$, then $T^{-1}(x,y,z)$ has second degree $d$ and the other
  degrees at least $d+2$. The first application of $H$ gives all three
  coordinates degree $d$. Repeated application then behaves as above.
  Thus $H^nT^{-1}$ gives first degree $d-(n-1)$ and gap $n-1$ for $n\geq1$.

Every minimum used here comes from a unique summand with coefficient
a unit times the original leading coefficient. This works over
$\mathbb Z$ and $\mathbb Z/p\mathbb Z$ for every $p>1$.
[Beridze–Bigelow–Traczyk, Theorem 3.1 and Corollary 3.2](https://arxiv.org/abs/1904.11730v3)

To handle all syllable signs and the terminal factor, take a nonempty
word and conjugate to cyclically reduced form. A single-type word is
detected by the nonconstant eigenvalue $-u$ of $H$, which also occurs in
$C$. For a mixed word write each syllable as $T^{r_i}H^{n_i}T^{-r_i}$
where $n_i>0$. The representatives $r_i=0,1,2,3$ correspond respectively
to positive $H$, positive $C$, negative $H$, and negative $C$. Consecutive
representatives, including across the cyclic boundary, differ by an odd
number since generator types alternate. Conjugating the mixed product
by $T^{-r_1}$ gives
$$H^{n_1}T^{\delta_1}\cdots H^{n_k}T^{\delta_k},
\qquad \delta_i=r_{i+1}-r_i\pmod4,\quad r_{k+1}=r_1,$$
with each $\delta_i$ represented by $+1$ or $-1$.

Start this product on $e_1$ and apply blocks from right to left. For cubes
every $n_i\geq3$, so each block returns to gap at least two and strictly
decreases the first-coordinate degree. The final vector differs from
$e_1$. This proves that $H^3,C^3$ freely generate, including words with
negative powers. The cyclic argument handles the endpoint directly by
tracking an observable change of degree.

## Short syllables

One can also keep a weak return region with gap at least one. Write
$g_i=n_i$ for $\delta_i=+1$ and $g_i=n_i-1$ for $\delta_i=-1$.
The transitions prove that a cyclic word is detected if every $g_i\geq1$
and each $g_i\geq2$ whenever the next block in action order uses $T^{-1}$.
This admits exponent one in a positive-$T$ block followed by another
positive-$T$ block and exponent two in a negative-$T$ block followed by a
positive-$T$ block. For example, it detects the commutator $HCH^{-1}C^{-1}$
with all exponents of magnitude one, and the mixed square word $H^2C^2$.

The original gap-two bounds are sharp on the original domain. The
initial vector $e_1$ gives the following exact witnesses.

| Transition | Output | Gap |
| --- | --- | ---: |
| $HT$ | $(u-1,-1,t-1)$ | 1 |
| $HT^{-1}$ | $(1,1,1)$ | 0 |
| $H^2T^{-1}$ | $(1-u,1,1-t)$ | 1 |

Simply letting $T^{-1}$ act on every vector in the weak region also fails.
Starting with $e_1$, the successive short blocks give
$$HT^{-1}HTe_1=(1-t,u-t,u-t+t^2).$$
The first coordinate now has degree zero while the other two have degree
$-1$. This is a reachable cancellation, since $HTe_1$ belongs to the
gap-one region. If $x$ has degree $d$ and $z$ has degree $d+1$, the
first coordinate $x+(u-1)z$ of $HT^{-1}(x,y,z)$ cancels in degree $d$
exactly when those two leading coefficients sum to zero. Tracking this
coefficient relation along the remaining short transitions is a concrete
next step.

## Every signed unit syllable

The failed gap-one transition is regular when the leading coefficients
are included. Put $K=HT$ and $J=HT^{-1}$. For a nonzero integer $a$, use
two sets of Laurent vectors, with each row written at its least degree $d$.

| State | First coordinate | Second coordinate | Third coordinate |
| --- | --- | --- | --- |
| $F(a)$ | $a t^d + O(t^{d+1})$ | $-a t^{d+1}+O(t^{d+2})$ | $-a t^{d+1}+O(t^{d+2})$ |
| $G(a)$ | $O(t^{d+1})$ | $a t^d+O(t^{d+1})$ | $a t^d+O(t^{d+1})$ |

Here $O(t^k)$ means a Laurent polynomial supported in degrees at least $k$.
The two actions are
$$K(x,y,z)=((u-1)x-uy+z,-x+z,(t-1)x+z),$$
$$J(x,y,z)=(x+(u-1)z,x-z,x-z-t(y-z)).$$
On $F(a)$, $K$ gives $F(a)$ at degree $d-1$, and the first-coordinate
cancellation in $J$ gives $G(a)$ at degree $d$. On $G(a)$, $K$ gives
$F(-a)$ at degree $d-1$, and $J$ gives $F(a)$ at degree $d-1$.
Starting at $(1,-t,-t)$ in $F(1)$, at least one degree drop occurs in every
sequence of two or more blocks. Thus all mixed cyclic words whose
syllables have absolute exponent one are detected, with arbitrary signs.
These particular transitions also work over $\mathbb Z/p\mathbb Z$
for every $p>1$, since the leading coefficient changes only by sign.

The matrix-level orbit result is Lean-verified by
`Burau4.CubePingPong.unitTurnProduct_ne_one`. This proof represents a
scaled state by polynomials with the prescribed coefficients and compares
constant terms. The passage from cyclic free-group words to the signed
matrix blocks is the paper argument above.

The matrices also give two direct constraints on possible extensions.
The matrix $J^2$ has first column $(u,0,0)^{\mathsf T}$, polynomial
off-diagonal entries in the first row, and no exponent below $-1$ in
its lower square. This lets two successive inverse unit turns strictly
decrease degree while preserving any positive first-coordinate gap.
In contrast, $KJ$ fixes the explicit gap-one vector
$(1-t+t^2,t^2-t,t^2)$, so the entire first-dominant region cannot see a
strict decrease for every word. The displayed identities and the fixed
vector check are certified in `Proofs/UnitSyllables.lean`.

## Every signed syllable of absolute exponent two

This section is a paper proof over the integral Laurent ring. Set
$Q=H^2T$ and $M=H^2T^{-1}$. Write $D(a,c)$ for vectors normalized at
degree zero with $x=a+O(t)$ and $y,z=c t^2+O(t^3)$. Both parameters
are integers. We use the following exact matrix entries, with
$[t^j]$ denoting a coefficient and $e_i$ a standard column.

- $W=t^3M^3$ has polynomial entries. Its constant matrix is
  $\left[\begin{smallmatrix}1&0&-1\\0&0&1\\0&0&1\end{smallmatrix}\right]$.
  Its first-column coefficients of degrees one and two are
  $(-2,0,0)^{\mathsf T}$ and $(2,1,1)^{\mathsf T}$. Hence $W$ takes
  $D(a,c)$ to $D(a,c+a)$, including when either parameter is zero.
- Write $L=t^2KM^2$. Its first column is polynomial with constant $e_1$
  and lower coefficients $-1,-1$ in degree one. Its second column is
  polynomial. The third column starts at degree $-2$ with coefficient
  $e_1$ and has lower coefficients $-1,-1$ in degree $-1$.
  Therefore $L$ takes $D(a,c)$ to the polynomial shape of $F(a+c)$
  at degree zero. The leading coefficient is controlled if $a+c\ne0$.

Start with $D(a,a)$ for $a\ne0$. After $m$ normalized applications of
$W$, the state is $D(a,(m+1)a)$. The final $K$ in $KM^{3m+r}$ sends
this to $F$ as follows.

| $r$ | Degree drop of $KM^{3m+r}$ | Leading coefficient after the drop |
| --- | ---: | ---: |
| $0$ | $3m+1$ | $a$ |
| $1$ | $3m+2$ | $-a$ |
| $2$ | $3m+2$ | $(m+2)a$ |

For $r=0$, $K$ applies to a first-coordinate gap of at least two.
For $r=1$, $J$ first gives equal leading coefficients in all three
coordinates, then $H$ gives $F(-a)$ with one drop and $K$ gives another.
The case $r=2$ uses the calculation of $L$. Finally, $tH$ sends a
normalized $F(b)$ to $D(-b,-b)$. Thus each $QM^r$ strictly decreases
degree and returns to the same $D(a,a)$ family. The factor $m+2$ is
nonzero over $\mathbb Z$ and can vanish in finite characteristic.

A cyclic matrix word containing $Q$ rotates to a concatenation of
blocks $QM^r$. Start at $(1,t^2,t^2)$ and apply these blocks. It follows
that the matrix is nonidentity. An all-$M$ word is detected by taking
its cube and using $W^mD(1,0)=D(1,m)$. The cyclic conjugation above
therefore detects every signed mixed word whose syllables all have
absolute exponent exactly two.

## Higher powers on one orientation and mixed even syllables

The square argument allows larger powers on one turn orientation.
The same calculation of $KM^r$ starts with $D(a,0)$ as well as with
$D(a,a)$. The only change is in the case $r=3m+2$, whose new leading
coefficient is $(m+1)a$. For $Q_n=H^nT$ and $n\geq2$, apply
$H^{n-1}$ to the final $F$ state. This gives $D(b,b)$ if $n=2$ and
$D(b,0)$ if $n>2$, with a strict degree drop. Thus a cyclic word is
detected if all its syllables have absolute exponent at least two
and the negative turns all have exponent two. Inverting the cyclic word
interchanges the two turn orientations.

For larger even exponents, the following additional weighted transition
is exact. The matrix $tM^2$ takes $D(a,c)$ to a polynomial triple with
constant tuple $(c,-a,-a)$. It follows that $t^3H^2M^2$ preserves the
weighted state $D$ and acts by $(a,c)\mapsto(c,-a)$. Together with
$(a,c)\mapsto(a,c+a)$ for $W$, these are invertible leading maps.
Every nonempty positive product of the unscaled blocks $M^3$ and
$H^2M^2$ is detected, including products with an exponent-four block
$H^4T^{-1}$ followed by an exponent-two block $H^2T^{-1}$.

The remaining mixed problem includes combining these weighted transitions
with the rank-one resets from $Q$. For instance, the invertible map for
$t^3H^2M^2$ takes $D(a,a)$ to $D(a,-a)$. The next $L$ transition has
predicted first coefficient $a+(-a)=0$. This is an exact reachable
cancellation in the weighted state. Full freeness of the square
generators would also need cyclic words with a mix of magnitudes two
and larger even exponents.

## Verification

The independent rational-cone proof in `Proofs/LongSyllables.lean` adapts
the companion project's module to this challenge's folding basis. Lean
checks `Burau4.LongSyllables.powers_injective` for any independently chosen
exponents at least three. It also checks `square_cross_iff`, which describes
exactly which oriented square turns map an entire rational cone into the
next one. These analytic cones are evaluated at the exact rational
specialization $t=-10$. The Laurent valuation arguments above establish
different short-word classes.

The accompanying exact arithmetic script verifies both source conventions,
the short-block products, and the finite Laurent coefficients used in the
weighted proof. The group-level valuation arguments for the signed
square syllables and the higher-even blocks are paper proofs.

Run these checks with the pinned toolchain and Python.

```sh
lake build +Proofs.LongSyllables +Proofs.UnitSyllables
python3 notes/free-group-ping-pong.py
lake env lean --stdin <<'LEAN'
import Proofs.LongSyllables
import Proofs.UnitSyllables

#print axioms Burau4.LongSyllables.powers_injective
#print axioms Burau4.LongSyllables.square_cross_iff
#print axioms Burau4.CubePingPong.basisChange_isUnit
#print axioms Burau4.CubePingPong.foldMatrix_false_change
#print axioms Burau4.CubePingPong.foldMatrix_true_change
#print axioms Burau4.CubePingPong.unitTurnProduct_ne_one
#print axioms Burau4.CubePingPong.positive_negative_fixed
LEAN
```
