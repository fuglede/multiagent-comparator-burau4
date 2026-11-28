# Exterior-square detection of cyclic Laurent turn blocks

[Task](../tasks/exterior-turns.md)

Write $H$ for the first folding matrix in the simultaneous Laurent
basis, $T$ for the quarter turn, $Q=H^2T$, $M=H^2T^{-1}$, and
$J=HT^{-1}$. [Basis and turn matrices](../Proofs/PingPongConventions.lean)

Every nonempty product of matrices in the following family is nonidentity.
$$
 \{Q,J\}\cup
 \{H^h B:h\ge0,\ B\in\{M^3,QM,QM^2,QM^3,HM,HM^2,HM^3,JM,JM^2\}\}.
$$
In particular repeated $QM^2$ resets and arbitrary left weights on
them are allowed. Consecutive $Q$ runs and intervening $J$ turns have
no length restrictions.

In a cyclic alternating signed word, this proves detection if each
positive turn of magnitude greater than two has an immediately
following bare $M$ (a negative turn of magnitude two) in written
matrix order, and all other positive turns have magnitude two.
Negative turns can have any positive magnitude, including one.
For the factorization, rotate to start before a syllable other than
$M$. Each such syllable takes the maximal contiguous bare $M$ run
to its right. Write the run length as $3k+d$, $0\le d<3$.
For a positive turn of exponent $n\ge2$, use
$H^{n-2} Q M^d(M^3)^k$. If $d=0$ and $n>2$, take one triple $M^3$
into the weighted left block, giving $H^{n-2} Q M^3$. For a negative
turn of exponent $n\ge3$, use $H^{n-3}(H M^{d+1})(M^3)^k$. For a negative unit turn,
use $J M^d(M^3)^k$. An all-$M$ word is detected by cubing it and using
$M^3$. The all-single-generator powers are detected separately by
the eigenvalue $-t^{-1}$ and conjugacy.

High positive turns followed by a non-$M$ syllable need the separate
treatment discussed below. Swapping the two folding generators preserves
the Laurent kernel and flips every outgoing turn sign, since the frame
permutation is $(0\ 1)(2\ 3)$. This gives the criterion with both turn
signs exchanged. [Checked Nielsen moves](../tasks/nielsen-kernel-invariance.md)

## Weighted exterior square

Use original weighted coordinates $(x,z/t^2,(y-z)/t^3)$ and take
the ordered two-coordinate minors $(12,13,23)$. Write the three
exterior coordinates as $(X,Y,Z)$. A block of scale $s$ is multiplied
by $t^s$ after taking its exterior-square matrix in this basis.
The scales below give polynomial matrices.

For $mathcal P=t\bigwedge^2 Q$, the first two coordinates modulo
$t^2$, on polynomial inputs, are given by $A+tB$ with
$$
 A=\begin{pmatrix}0&1\\-1&1\end{pmatrix},\qquad
 B=\begin{pmatrix}1&-1\\1&-1\end{pmatrix}.
$$
The third coordinate is exactly $-X$. The third column in the first
two coordinates is $(-t^2+t^3,-t^2)^{\mathsf T}$. This also handles
inputs for which $Z$ has a simple pole and $X,Y$ are polynomials.

For the other blocks, the following are the exact constant and
linear pairs from their first columns. The second and third columns
are divisible by $t^3$ and $t^4$ respectively.

| Block | Exterior scale | Constant pair | Linear pair |
| --- | ---: | ---: | ---: |
| $M^3$ | 6 | $(1,1)$ | $(-3,-2)$ |
| $QM$ | 3 | $(1,0)$ | $(0,1)$ |
| $QM^2$ | 5 | $(1,0)$ | $(-1,1)$ |
| $QM^3$ | 7 | $(1,0)$ | $(-2,1)$ |
| $HM$ | 3 | $(-1,-1)$ | $(1,1)$ |
| $HM^2$ | 5 | $(-1,-1)$ | $(2,2)$ |
| $HM^3$ | 7 | $(-1,-1)$ | $(3,3)$ |
| $JM$ | 3 | $(-1,0)$ | $(1,0)$ |
| $JM^2$ | 5 | $(-1,0)$ | $(2,0)$ |

Normalize dynamically by the minimum valuation of the first two
coordinates, and denote their first two jets by $X=a+bt+O(t^2)$
and $Y=c+kt+O(t^2)$. The letter $k$ in this jet notation is a coefficient,
independent of the exponent indices below. The following states
are allowed after a block other than $Q$.

- $U_d$ has $a=c\ne0$, $k-b=da$, and polynomial third coordinate.
- $V_d$ has $a\ne0$, $c=0$, $k=da$, and polynomial third coordinate.
- A state with a simple pole has $a\ne0$, $c=0$, $k=p$, and
  $Z=pt^{-1}+O(1)$.

The first two classes use $d\in\{0,1\}$. The seed $(1,0,0)$
is $V_0$. On a state with a simple pole, the first $mathcal P$
removes it. The pole contributes $-pt$ to both first coordinates,
exactly as if one initially replaced $k=p$ by $k=0$ and used a
polynomial input. Therefore all positive powers of $\mathcal P$
have the same first two jets as for the corresponding $V_0$ input.

In $\mathbb Z[t]/(t^2)$, $(A+tB)^3=-I+tC$ with
$$C=\begin{pmatrix}1&1\\-1&2\end{pmatrix}.$$
Thus $\mathcal P^{3j+r}$ preserves the nonzero first pair and its
first coordinate has nonzero constant except when $r=2$ from
$U_d$ or $r=1$ from $V_d$. At a collision the first linear coefficient
is $(-1)^j a(j+1+d)$ in both cases. Its companion second constant
is $(-1)^{j+1}a$. This follows by multiplying
$(-1)^j(I-jtC)$ by the residual action for $r=1,2$.
The first coordinate therefore has valuation zero or one.
The pair never needs a new normalization during a $Q$ run,
so each actual $Q$ gives one strict valuation drop.

Apply a block from the table following any $Q$ run, including an
empty run. The nonzero first coordinate of valuation zero or one
survives through the first column. Divide by $t$ exactly when
its valuation was one. The other columns contribute in degrees
at least two after this division, even in the presence of a simple
pole in $Z$. The new first pair has nonzero first constant
and the two jets satisfy the indicated $U_d$ or $V_d$ condition.
The third coordinate is polynomial. Thus this block drops the
pair valuation by its scale minus at most one.

Extra leading powers of $H$ on these blocks are safe.
The normalized exterior matrix $\mathcal Y=t\bigwedge^2 H$ is
$$
\begin{pmatrix}
 -1+t&-t&t^5\\
 -1&0&-t^4\\
 0&0&-t^2
\end{pmatrix}.
$$
On either class after a rank-one reset its new constants are
$a'=c'=-a$. The new derivative difference is $c-a$,
which equals $0$ if $c=a$ and equals $a'$ if $c=0$.
So it returns to $U_0$ or $U_1$, at one strict drop for each power.

Finally the normalized exterior matrix $t\bigwedge^2J$ is
$$
\begin{pmatrix}
 -1&-t^3&-t^4+t^5\\
 0&t^2&t^3-t^4\\
 0&1&-t^2
\end{pmatrix}.
$$
When $a\ne0$, it returns to $V_0$ even from a simple pole and drops
valuation by one. If $a=0$ the input comes from a nonempty $Q$ run,
hence $Z$ is polynomial and $b\ne0$. Divide by $t$ to normalize the
first pair, yielding $a'=-b$, $c'=0$, $k'=c$, and third
coordinate $ct^{-1}+O(1)$. This is exactly the simple-pole state,
with zero net valuation drop at this $J$ step.

The strict contributions add. If a nonempty product has any
$Q$ or table block, it strictly decreases the pair valuation.
Otherwise it consists only of $J$ and each step on the chosen seed
drops valuation. An identity Laurent matrix would also act as the
identity on the exterior square, leaving the seed's pair unchanged.

## Two limitations of the first-order wedge state

A positive unit turn $K=HT$ has normalized exterior scale two.
Apply $\mathcal P^2$ then normalized $K$ to the seed and divide the
pair by its common $t$. The resulting entries begin
$(t^2+O(t^3),1+O(t),-t^{-1}+O(1))$. Applying normalized $J$ to
this gives leading orders $(2,3,0)$ with leading coefficients
$(-1,1,1)$. Thus the pair loses two degrees, the third coordinate
requires a double pole at pair scale, and the actual $J$ increases
the pair valuation by one. Exact enumeration of action prefixes of
length at most three in $Q,J,K$ from this seed found no local pair
increase. This shortest excess occurs as a subproduct of
the cyclic turn product $Q^2 J K Q^2$, whose six signed turns sum to
four. It obstructs the single-pole proof, while earlier steps in the
product still contribute a strict net decrease.

Bare high positive turns need different control as well. Start by
applying the normalized $M^3$ to the seed, then apply in action order
$\mathcal P^2,\mathcal Y^2,\mathcal P^2$. The first $\mathcal Y$
requires dividing by $t$ and gives first pair $(-1,-2)$.
The second $\mathcal Y$ returns to $(1,1)$ but with derivative
difference $-1$. The final $\mathcal P^2$ has first pair $(0,-1)$
and also zero first derivative. This puts the next reset outside
the zero-or-one-loss part of the argument.

The next local lemma would bound the total first-pair loss through a
positive unit turn and subsequent negative-unit and square-turn factors,
allowing the double pole and recovering a controlled pair. For bare
higher positive turns, the corresponding lemma would track the
quadratic first coefficient through $H^hQ$ and the next $Q$ run
when the first constant and derivative both vanish.

Run `python3 notes/exterior-turns.py` from the
repository root. The script checks the polynomial identities and
both limitations by exact Laurent arithmetic. The cyclic detection
is a paper proof from the checked coefficient data.
