# The joint specialization kernel on the parity cover

[Task](../tasks/fold-even-jet.md)

Work in the free folding group $F=\langle a,b\rangle$ with
$a=\sigma_3\sigma_1^{-1}$ and $b=\sigma_2a\sigma_2^{-1}$. Let $E$
be the kernel of the exponent-sum map $F\to (\mathbb Z/2)^2$.
The common kernel of the folding matrices at $t=-1$ and at
$t=1+\epsilon$ over $\mathbb Z[\epsilon]/(\epsilon^2)$ is $[E,E]$.
Lean verifies the common-kernel equality in
`Burau4.EvenFold.joint_kernel_eq` and the Laurent consequence in
`Burau4.EvenFold.mem_commutator_even_of_rho_eq_one`. The comparison
words below are checked by exact Laurent arithmetic.

The [mod-three cover](fold-three-cover.md) gives another checked
obstruction. It detects a family arbitrarily deep in the lower
central series of the parity cover.

The [quaternion cover](fold-quaternion-cover.md) refines the parity
test by four integral coordinates. The square-zero increments at
minus one also yield an [injectivity theorem for word equations](fold-rigidity.md)
on the full folding image.

## Generators and specializations

Use the four coset representatives $1,a,b,ab$ for $E$. For a parity
state $p$, let $r_p$ denote its representative. Rewrite a positive
step $x$ at $p$ as $r_p x r_{p+\bar x}^{-1}$. A negative step is the
inverse of the corresponding positive step. The factors telescope
along a word in $E$ because its initial and terminal states are both
zero. The only nonidentity positive steps, in the order used below,
are

$$
s_1=a^2,\quad s_2=bab^{-1}a^{-1},\quad s_3=b^2,\quad
s_4=abab^{-1},\quad s_5=ab^2a^{-1}.
$$

Thus these words generate $E$. The coset argument only uses generation.

At $t=-1$, direct substitution of the two folding matrices yields the
map from the two integral exponent sums $(m,n)$ given by

$$
\begin{pmatrix}
1-n&-m-n&n\\
0&1&0\\
-n&-m-n&1+n
\end{pmatrix}.
$$

Adding the exponent pairs multiplies these matrices. In particular the
specialized identity is equivalent to $m=n=0$ and forces membership in
$E$. At $t=1$, all five $s_i$ have identity matrix. On $E$ the
specialization at $1+\epsilon$ therefore has the form $I+\epsilon D$,
where $D$ is additive under multiplication. Write $D_i$ for the matrix
of $s_i$. Its first row and the two exponent sums are as follows.

| Word | Exponents | First row of $D_i$ |
| --- | --- | --- |
| $s_1$ | $(2,0)$ | $(-2,1,0)$ |
| $s_2$ | $(0,0)$ | $(0,-2,0)$ |
| $s_3$ | $(0,2)$ | $(-1,-1,1)$ |
| $s_4$ | $(2,0)$ | $(2,1,0)$ |
| $s_5$ | $(0,2)$ | $(1,1,-1)$ |

The full tangent matrices satisfy $D_4=-D_1-D_2$ and $D_5=-D_3$.
The first three are independent, so the first-order image at $1$
has rank three on $E$.

## Joint kernel and comparison

Combine the two exponent sums and the three first-row derivatives
into five additive coordinates on $E$. With the displayed generator
columns, their determinant is $64$. If a word satisfies both
specialized identity tests, express it as a product in the $s_i$ and
their inverses. Its five signed multiplicities must all be zero by the
determinant calculation. Its image in the abelianization of $E$ is
then trivial, so the word belongs to $[E,E]$. Conversely, both
specializations have abelian image on $E$ and therefore kill $[E,E]$.

The integral Laurent kernel is contained in $[E,E]$. This constraint
can be used together with the first-order filter at $-1$. Their
intersection is proper in each filter kernel. With
$[u,v]=uvu^{-1}v^{-1}$, the word $[[[a,b],a],a]$ has first-order
identity at $-1$, but at $1$ its first derivative has first row
$(8,4,0)$. The word $[a^2,b^2]$ lies in $[E,E]$, but the middle diagonal
derivative at $-1$ is $-8$.

## Replay

Run `python3 notes/fold-even-jet.py` from the repository root. It
multiplies the Artin generator matrices in the challenge's column
convention and checks the constant matrices, derivative coordinates,
ranks, and the two comparison words with exact integer arithmetic.

The Lean proof uses the pinned toolchain. It verifies the Schreier
generation, both specializations, and independence of the five
coordinates by integral linear equations.

```sh
lake build Proofs.EvenFold
lake env leanchecker Proofs.EvenFold
lake env lean --stdin <<'LEAN'
import Proofs.EvenFold

#print axioms Burau4.EvenFold.joint_kernel_eq
#print axioms Burau4.EvenFold.mem_commutator_even_of_rho_eq_one
LEAN
./scripts/check
```
