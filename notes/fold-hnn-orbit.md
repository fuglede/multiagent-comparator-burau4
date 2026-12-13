# The single-entry stabilizer as an HNN vertex group

[Task](../tasks/fold-hnn-orbit.md)

Let $a,b$ be the challenge folding generators, $c=b^{-1}ab$,
and $H=\langle a,c\rangle$. The free group on $a,b$ has HNN
presentation $\langle a,c,b\mid bcb^{-1}=a\rangle$. This $H$
is the fixed subgroup for the single-entry shear test. Each
element of $H$ fixes the first Burau line $\ell=\langle e_1\rangle$.
Below $A,B,C$ are the corresponding matrices. The projective
calculations use the Laurent field inside $\mathbb Q((t^{-1}))$.

## Faithfulness on the vertex group

On the quotient by $\ell$, $A$ acts on slope $r=z/y$ by
$r\mapsto t-tr$. Its two fixed slopes are $\infty$ and
$r_A=t/(1+t)$. Write $u=t^{-1}$ and normalize the valuation with
$\nu(u)=1$. In the finite coordinate $r-r_A$, $A$ acts by $-t$.
Use the two ping-pong sets where $\nu(r-r_A)\le-1$ and where
$\nu(r-r_A)\ge1$, with $\infty$ in the former.

The quotient of $C^{-1}$ has eigenvalues $-t$ and $1$ with slopes
$r_d=(1-t^2)^{-1}$ and $r_m=(1+t^3)^{-1}$, respectively.
The ratio $(r-r_d)/(r-r_m)$ transforms by $-u$, as follows by
writing in the two eigenlines. Use its two ping-pong sets where
the ratio has valuation at least one and at most minus one.
Both lie in $\nu(r)\ge2$, since outside that ball the two
differences have equal valuation, and the ratio at infinity is one.
This ball is disjoint from the two sets for $A$.
Each generator and inverse sends the complement of the opposite
set into its own set. For example $r=2$ lies outside all four.
Applying the four maps in reduced word order proves projective
faithfulness of $H$ on the quotient.

The projective stabilizer in $H$ of $\infty$ is $\langle a\rangle$,
and that of $r_d$ is $\langle c\rangle$. Indeed, one may remove
any end powers of the generator that fixes the indicated slope,
and then the alternating word sends it into a disjoint direction
domain. The same argument shows that the two slopes have disjoint
$H$-orbits. To see the cross assertion, remove the powers of $a$
from the right of a putative word taking $\infty$ to $r_d$, and
remove the powers of $c$ from its left. The remaining nonempty
word starts on the right with a $c$ syllable and ends on the left
with an $a$ syllable, so its image is in an $a$ domain.
An empty remaining word cannot identify the slopes either.

### Checked vertex specialization

Lean verifies the HNN presentation of the folding group using the
universal property of the HNN extension. `FoldingHNN.nonvertex_of_nonempty`
applies Britton's lemma to its reduced words. For a checked vertex
faithfulness proof, specialize the transverse action at $t=1/2$
and use the rational 2-adic norm. In homogeneous coordinates $(y,z)$
the two transverse matrices are $[1,0;1/2,-1/2]$ and
$[7,-27/4;8,-8]$. The two eigenforms for the first generator are
$y,z-y/3$. Those for the second generator are $z-4y/3,z-8y/9$.
The strict comparison of the norms in each pair gives the two sectors
for that generator and its inverse. If the norms in the second pair
are unequal, the ultrametric inequality gives $|z|_2\le |y|_2/4$.
Then $|z-y/3|_2=|y|_2$, so neither first-generator sector is entered.
Each generator, or its inverse, scales one of its two norms by 2
and thereby sends the complement of the opposite sector into its own.
`HNNVertex.integral_vertex_injOn` gives integral injectivity on
$H$ by the checked transverse specialization.

## Two eigenbases and their limitation

Use $X=x-y/(1+t)$ so $X=0$ is the Squier complement to
$\ell$. Put $d_A=B e_1=t e_3$, and let $m_A$ be the vector
with $(X,y,z)=(0,1,t/(1+t))$. Put $d_C=B^{-1}e_1$, with
plane coordinates $(y,z)=(1-t^2,1)$, and $m_C=B^{-1}m_A$,
with plane coordinates $(1-t-u,-u/(1+t))$.
On the bases $(\ell,d_A,m_A)$ and $(\ell,d_C,m_C)$,
respectively, $A,C$ are diagonal with eigenvalues
$(-u,-t,1)$ and $(-t,-u,1)$. The $B$ map from the $C$ frame
to the $A$ frame swaps the first two coordinates exactly.
The inverse map does the reverse swap.

For reference, in $(X,Y,Z)=(x-y/(1+t),y,z)$ the stable
letter and its inverse have matrices
$$
B=\begin{pmatrix}
0&-u^2/(1+t)&u^2(1+t^3)/(1+t)\\
0&-u&u-t\\
t&-1/(1+t)&1-t
\end{pmatrix},\qquad
B^{-1}=\begin{pmatrix}
0&-1/(1+t)&u\\
1-t^2&1-t-u&0\\
1&-u/(1+t)&0
\end{pmatrix}.
$$

The matrix from $C$ plane coordinates to $A$ plane coordinates is
$$
P=\begin{pmatrix}
t-1+u & (t-1)(1+u^2)/(1+t)\\
1-t^2 & 1-t-u
\end{pmatrix},
\qquad \det P=-1.
$$
At $t^{-1}=0$, both $P$ and its inverse have entry valuation matrix
$\left[\begin{smallmatrix}-1&0\\-2&-1\end{smallmatrix}\right]$.
At $t=0$ this matrix is
$\left[\begin{smallmatrix}-1&-2\\0&-1\end{smallmatrix}\right]$.
At the first place subtract one from the valuation of the
$\ell$ and $d$ coordinates. At the second place add one to
those valuations. In either case, call the adjusted valuations
$(L,D,M)$. At a frame change with $D\ne M$, both new plane orders
are $\min(D,M)-1$. If $D=M$, the leading plane terms can cancel.

In the exact action $b,b,a^{-1},b,b$ starting at $e_1$, the final
frame switch acts on $(L,D,M)=(-3,-3,-3)$ at the first place.
It gives the same triple rather than lowering both plane orders
to $-4$. That switch has unequal plane orders at the second place.
Simultaneous cancellation does occur. In action order
$b,b,b,b,b,a,b,c$, the last frame switch has
$(-3,-4,-4)$ at the first place and $(-4,-4,-4)$ at the second
place. Both triples remain unchanged. Both words are Britton-reduced.
A proof from strict no-cancellation at one of the two places
would therefore need another observable.

## Integral edge rigidity and the remaining cycle problem

For any orbit vector $v=W e_1$, unitarity for the Squier form
preserves its norm. If $v=(x,0,z)$, the norm equation becomes
$x\overline{x}+z\overline{z}=1$. Its constant Laurent coefficient
is the sum of squares of all integer coefficients of $x,z$.
Exactly one is a signed unit monomial and the other is zero.
Thus the projective orbit meets the plane
$\langle\ell,d_A\rangle$ in exactly its two endpoints.
Applying $B$ gives the same statement for $\langle\ell,d_C\rangle$,
and applying any $W$ gives it for all translated edge planes.

Map the Bass–Serre tree to the orbit graph of these projective lines
by $gH\mapsto\rho(g)\ell$. The two sets of neighbors at $H$ are
$h b H$ and $h b^{-1}H$. Their images have distinct directions
modulo $\ell$ by the vertex-group ping-pong calculation. Equivariance
gives local injectivity at every vertex. All edges join orthogonal
lines. This graph has no nonbacktracking closed path of length
four because two independent neighbors of a line have that line
as their unique common orthogonal line. At $t=i$, the normalized
Squier form is positive semidefinite of rank two. All orbit
vectors still have the same positive norm in its quotient, and
orthogonal neighbors alternate between complementary projective
lines in dimension two. The orbit graph therefore has no odd
closed path. In particular, a nonidentity kernel word would
give a closed nonbacktracking path of HNN length at least six.
Faithfulness would follow if the orbit graph were a forest.
The finite valuation cancellations above do not decide whether
any such cycle exists.

### Checked orbit consequences

Lean represents the first-axis orbit by cosets of the subgroup of
folding elements that commute with the first half-twist matrix. The
two graph directions adjacent to the base coset project at $t=1/2$ to
nonzero multiples of $(0,1)$ and $(1,4/3)$. Marked ping-pong proves
that their projective orbits under $H$ are disjoint, and each ray's
projective stabilizer is the corresponding cyclic vertex generator.
This gives `FoldingHNN.orbitHom_local_injective`. If the target graph
is acyclic, distinct source vertices have distinct images, so an
integral kernel word lies in the faithful vertex subgroup.
`FoldingHNN.faithfulness_of_forest` certifies this implication.

The conjugate of the first transposition under the $t=1$ permutation
specialization is a two-coloring of the orbit graph. This proves that
every closed walk has even length. For four edges, translate one edge
to the standard first and third axes. Write the two other first columns
as $X$ and $Y$, with coordinates numbered from one. Orthogonality to the
third and first axes gives $X_2=(1+t^{-1})X_3$ and $Y_2=(1+t)Y_1$.
Their mutual Squier pairing is then
$-(1+t)(1+t^2)\overline{X_3}Y_1$. Its vanishing forces $X_3=0$ or
$Y_1=0$, so one of the two opposite pairs coincides. A two-step Britton
check prevents backtracking in the image of a reduced HNN walk.
`FoldingHNN.stable_length_ge_six_of_kernel` proves that any nonidentity
integral kernel word has at least six stable letters in reduced HNN form.
The [normalized turn argument](fold-turn-intervals.md) raises this
bound to ten for kernel words by comparing degrees and the top two
Laurent coefficients. The general orbit graph cycle problem remains open.

### The integral folded lattice

The folded generators preserve the lattice with $y$ divisible by
$1+t$. Indeed $A$ fixes $y$, the $B$ row is $-uy+(u-t)z$,
and the $B^{-1}$ row is $(1-t^2)x-uy$. The basis
$(e_1,d_A,n_A)$ with $n_A=(1,1+t,t)$ gives the diagonal
normalized Squier form $\operatorname{diag}(1,1,s)$ and has
integral Laurent entries for every folded operator. In this
basis $A=\operatorname{diag}(-u,-t,1)$ and
$$
B=\begin{pmatrix}
0&s-1&s(1-u)\\
1&0&0\\
0&1-t&1-s
\end{pmatrix}.
$$
At $t=-1$ only $B$ acts nontrivially. Its $n$-th power takes the
first vector to $(1-n^2,2n-n^2,n^2-n)$, by a direct recurrence.
The normalized pairing of the images at heights $n,m$ is
$1-(n-m)^2$. Any orbit path projects to a walk on the integer
height line. A closed path necessarily reverses somewhere, so
the first-order problem must recover information lost at such
reversals.

### A local Laurent bandwidth identity

Move the middle of a length-two path to $\ell$ and use
$n_A=(1+t)m_A=(1,1+t,t)$. Its orthogonal neighbors have
integral coordinates $d_i d_A+q_i n_A$. In fact
$h(e_1,v)=0$ gives $y=(1+t)x$, then $q_i=x$ and
$d_i=t^{-1}(z-tx)$. Divide the Squier form by the norm of
$e_1$. The norms on $d_A,n_A$ are respectively $1,s$, with
$s=t+t^{-1}$, and these coordinates are orthogonal.
Each neighbor thus satisfies
$\operatorname{Norm}(d_i)+s\operatorname{Norm}(q_i)=1$.

Write $p=\bar d_1d_2+s\bar q_1q_2$ for the normalized
pairing and $\Delta=d_1q_2-q_1d_2$. Taking the determinant
of the two-vector Gram matrix gives
$$1-\operatorname{Norm}(p)=s\operatorname{Norm}(\Delta).$$
When the two neighbor lines are distinct, $\Delta\ne0$.
The degree in $s$ of a nonzero Laurent norm equals the
difference between its largest and smallest Laurent
exponents. The leading norm coefficient is the product of
the two extreme coefficients. Consequently
$\operatorname{span}(p)=1+\operatorname{span}(\Delta)$.
The pairing is nonzero and has positive span.

Raw width from the root does reach local maxima. For the
successive written-order vertices with representatives
$b^4,b^5,b^5 c b$, both the width of the integral orbit vector
and the width of the root-pairing numerator $(1+t)x-y$
are $7,9,8$. This path is nonbacktracking. The chord formula
does not give an ordering of all three radial widths.

### A local norm-one hexagon

At the $t^2+1$ place use the invariant uniformizer
$s=t+t^{-1}$. The completion is $\mathbb Q(i)((s))$, with
coefficient conjugation as involution. The diagonal edge form
$\operatorname{diag}(1,1,s)$ is anisotropic. For a nonzero
vector its norm has valuation
$\min(2\nu(x),2\nu(y),2\nu(z)+1)$. The first two orders
are even and their leading residual norm sum is positive
when both are minimal. The third order is odd, so it cannot
cancel either.

Nevertheless the local integral projective norm-one graph has
a hexagon. In cyclic order use the vectors
$$
(1,0,0),\quad (0,1,0),\quad (1,0,1),\quad
(-s,1,1),\quad (1,2s,-1),\quad (0,1,2).
$$
Each is orthogonal to its two displayed neighbors. The norms
have constant term one, so multiplying each vector by the
formal reciprocal square root of its norm gives six local
integral norm-one representatives. The six lines are distinct.
This shows that the residual rank-two form and local integrality
do not suffice to exclude cycles. The representatives obtained
by the square-root normalization are formal power series.
The Laurent orbit criterion is conditional on excluding cycles
with the global coefficients and the relevant edge labels.

### The hexagon also exists with integral formal coefficients

Replace $s$ by $4s$ in the six local vectors and multiply each third
coordinate by two. This preserves all six orthogonalities for the
original form $\operatorname{diag}(1,1,s)$. Each new norm has form
$1+4f(s)$ with $f(s)\in s\mathbb Z[s]$. The series
$\sum_{k\ge0}(-1)^k\binom{2k}{k}f(s)^k$ is the formal reciprocal square
root and has integral coefficients. The six normalized vectors thus
already give a hexagon over $\mathbb Z[[s]]$. This local construction
leaves the Laurent orbit problem open.

The two-vertex Stallings core for $H$ has an $a$ loop at each
vertex and an edge labeled $b^{-1}$ from the base vertex to the
second. Its two outward branches begin with $b$ at the base
vertex and $b^{-1}$ at the other. Appending labels traverses
right cosets $Hg$. Inverting the shortest labels gives
representatives of left cosets $gH$, namely $1,b$ and the reduced words
ending $b^{-1}$ or $bb$.
There are $1+2\cdot3^{r-1}$ representatives through radius
$r\ge1$. Since $H$ preserves $\ell$, this is a further exact
reduction for the single-entry zero sieve.

Run `python3 notes/fold-hnn-orbit.py` from the repository root.
It replays the frame identities, both cancellations, the bandwidth
reversal, and the local hexagon. The subgroup and orbit graph
arguments are paper proofs.
