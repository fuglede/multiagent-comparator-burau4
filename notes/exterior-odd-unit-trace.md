# Odd runs of negative units

Write a nonempty cyclic product as the action-ordered intervals
$H^{a_i}QJ^{2k_i+1}$, where $a_i\ge -1$ and $k_i\ge0$.
The positive turn has magnitude $a_i+2$, with $H^{-1}Q=K$.
In the signed turn transfer, the total number of turns is even
and the signed sum is $-2\sum_i k_i$. Thus the transfer applies
when $\sum_i k_i$ is even.

There are two detection tests for this family.

- A signed matching sum gives the coefficient of the lowest
  candidate trace pole at $t=0$. In particular it survives for
  arbitrary odd negative runs when all positive magnitudes
  have the same parity.
- The $t=-1$ specialization detects a product whenever either
  of two alternating sums is nonzero. This covers arbitrary
  positive magnitudes when all negative run lengths are
  $1\bmod 4$, or when the number of positive turns is odd
  and the signed turn transfer applies.

Together the tests detect every admissible product of at most
three intervals.

## Sparse factors and the trace

Use the [same $H$ eigenbasis](exterior-trace-matchings.md) and
write a bar for a matrix in that basis. Put
\[
D_a=\operatorname{diag}(1,(-t)^a,t^{2a}),\qquad
C=-(1+t)t^2\overline Q,\qquad
O_k=t^{k+1}\overline J^{\,2k+1}.
\]
The normalization of the interval is
$D_a C O_k=(-1)^{a+1}(1+t)t^{a+k+3}\overline{H^aQJ^{2k+1}}$.
Multiplication gives
\[
C O_0=
\begin{pmatrix}
0&t(1-t^4)&-t^2(1+t^3)\\
0&t^2(1+t^3)&-t^3(1-t^2)\\
-t^3(1+t)&0&0
\end{pmatrix},\qquad
t\overline J^{\,2}=
\begin{pmatrix}1&0\\0&B\end{pmatrix},
\quad
B=\begin{pmatrix}
1-t+t^2&t(t-1)\\
(t-1)(1+t^2)&t(1-t+t^2)
\end{pmatrix}.
\]
The constant coefficient $B(0)$ is idempotent, with first
column $(1,-1)^{\mathsf T}$ and zero second column.
The second column of $B$ is $-t(1,-1)^{\mathsf T}+O(t^2)$.
These column formulas also hold for $B^k$ for every $k\ge1$
by multiplying one column at a time. Together with the
exact $k=0$ formula, they give the following table for every
$k$ after conjugating $D_a C O_k$ by $\operatorname{diag}(1,1,-t)$.
Each pair is (order, leading coefficient). Dashes denote zero entries.
\[
\begin{pmatrix}
-&(1,1)&(1,1)\\
-&(a+2,(-1)^a)&(a+2,(-1)^a)\\
(2a+4,1)&-&-
\end{pmatrix}.
\]

In a closed trace path, every state 1 is followed by state 3
and every state 3 is preceded by state 1. The path is therefore
specified by a matching on the cyclic list of factors.
The edge $i\to i+1$ places states 1 and 3 after factors
$i$ and $i+1$, respectively. Uncovered vertices have state 2.
A singleton has no edge. For two vertices the two directed
cyclic edges are separate choices. The row order and leading
coefficient in the table are independent of which of the
allowed columns supplies the entry, so the replacements on
disjoint edges contribute independently.

Relative to the all-2 path, an edge has order increment
$a_{i+1}-a_i+1$ and sign $(-1)^{a_i+a_{i+1}}$.
Let $e$ be the minimum total order increment of any matching
and $s$ the sum of the signs of all matchings attaining $e$.
The empty matching gives $e\le0$. After undoing the interval
scalings, the first candidate trace order and its exact
coefficient are
\[
e-\sum_i(k_i+1),\qquad (-1)^n s
\]
for $n$ intervals. Higher terms in the entries have strictly
higher order than their path's leading term. If $s\ne0$,
the negative order proves that the matrix is nonidentity.
If all $a_i$ have the same parity, all edge signs are
positive and $s>0$. For mixed parities the minimum-order
matching recurrence computes the signed sum without expanding
the Laurent product.

## Specialization at minus one

Evaluate in the adjusted Laurent frame before the $H$
eigenbasis change. Let $H_0=H(-1)$, $U=(QJ)(-1)$, and
$S=(QJ^3)(-1)$. Direct multiplication gives $J(-1)^4=I$ and
\[
H_0=I+N_H,\quad U=I+N_U,\quad
N_H=\begin{pmatrix}0&-1&1\\0&1&-1\\0&1&-1\end{pmatrix},\quad
N_U=\begin{pmatrix}-1&-3&2\\1&3&-2\\1&3&-2\end{pmatrix},\quad
S=\begin{pmatrix}0&3&-4\\-1&-4&4\\-1&-3&3\end{pmatrix}.
\]
All four products of two matrices from $\{N_H,N_U\}$ vanish.
The matrices $N_H,N_U$ are linearly independent by entries
$(2,1)$ and $(2,2)$. Also $S^2=I$ and $S$ conjugates
each of $N_H,N_U$ to its negative.

The accumulated specialization has the form
$(I+hN_H+dN_U)S^f$. Starting at $(h,d,f)=(0,0,0)$,
apply the following updates in action order.
\[
\begin{array}{c|ccc}
 &h'&d'&f'\\\hline
k_i\text{ even}&h+a_i&d+1&f\\
k_i\text{ odd}&a_i-h&-d&1-f
\end{array}
\]
For a signed turn product, the odd $k_i$ occur an even number
of times and $f=0$. If $h$ or $d$ is nonzero, the specialized
matrix differs from the identity. If all $k_i$ are even,
$d=n>0$. For odd $n$, $d$ is odd because the number of
increments is odd. For two intervals, both $k_i$ are even
or both are odd. In the latter case $h=a_2-a_1$. Equality
of the two weights is covered by the trace test.

For the mixed weights $(a_1,a_2)=(1,0)$ with $k_1=k_2=0$,
the leading matching sum vanishes, and the specialization
has $d=2$. With $k_1=k_2=1$ it has $d=0$ and $h=-1$.
Both tests vanish for the action-ordered list
$(a_i,k_i)=((1,0),(0,1),(1,0),(0,1))$. The exact trace
in that case still has a pole of order four. Extending
the argument requires controlling the trace beyond its
first candidate coefficient when the specialization is
also the identity.

## Verification

The Lean module checks the edge cost and sign, the multiplication
law and injectivity of the integer translations, and the
reflection action. The matrix and trace reductions are paper
arguments. The exact replay checks the Laurent input identities,
the specializations, and short products with cancellations.

~~~sh
python3 -B notes/exterior-odd-unit-trace.py
lake build +Proofs.ExteriorOddUnitTrace
lake env leanchecker Proofs.ExteriorOddUnitTrace
~~~
