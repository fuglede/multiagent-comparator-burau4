# Alternating adjacent positive magnitudes

In the [odd-run setting](exterior-odd-unit-trace.md), suppose
the weights $a_i$ alternate between $b+1$ and $b$, where
$b\ge -1$. The positive magnitudes are then adjacent integers.
Group each higher interval with the lower interval that follows
it in action order. The leading action of each pair lies in
one common plane. Its restriction is a fixed rotation if the
higher interval's negative run has length at least three, or
a fixed rank-one map if that run has length one.

This detects arbitrary nonempty products when every higher
interval uses a length-one run, or when every higher interval
uses a run of length at least three. The lower intervals'
odd run lengths are arbitrary. The criterion below includes
mixed higher intervals as well. For the signed turn transfer,
the sum of the $k_i$ in the odd runs $J^{2k_i+1}$ must be even.

## The second coefficients of one interval

Use the previous eigenbasis, conjugation by $\operatorname{diag}(1,1,-t)$,
and normalized matrix $D_a C O_k$. Divide it further by $t^{a+2}$.
The result has the form
\[
R_{a,k}=
\begin{pmatrix}
0&t^{-a-1}\xi&t^{-a-1}\xi'\\
0&(-1)^a\eta&(-1)^a\eta'\\
t^{a+2}(1+t)&0&0
\end{pmatrix}.
\]
All four series $\xi,\xi',\eta,\eta'$ are $1+O(t^2)$.
For $e=\mathbf1_{k>0}$ their differences are
\[
\xi'-\xi=-e t^2+O(t^3),\qquad
\eta'-\eta=-t^2+O(t^3).
\]
For $k=0$ these are entries of the exact matrix $C O_0$.
For $k\ge1$, write the previous $2$ by $2$ matrix $B$ as
\[
B=P+t^3E,\qquad
P=\binom{1}{-1}(1-t+t^2,-t+t^2),\qquad
E=\begin{pmatrix}0&0\\1&1\end{pmatrix}.
\]
Here $P^2=P$ and $P(0)E=E P(0)=0$. Hence $B^k=P+O(t^4)$
for $k\ge2$. For $k=1$ the error $t^3E$ acts on the second
entry of each upper row of $C O_0$, whose order exceeds the
first entry's order by one. The error therefore has relative
order at least three in both columns, including after
dividing the third column by $-t$.

In each upper row, the difference of the original two entries,
divided by the leading power of $t$, is $1+t+O(t^3)$.
Multiplication by $P$ contributes $1-t+t^2$ in the first of
the two columns and, after dividing by $-t$, $1-t$ in the
second. This gives relative coefficients $1+O(t^3)$
and $1-t^2+O(t^3)$, as claimed.

## Pair normalization and cyclic criterion

Set $\sigma=(-1)^b$ and use coordinates
$(X,U,V)=(t^{b+1}x,t^{-1}(y+z),z)$ after the previous
diagonal conjugation. In these coordinates
$t^{-1}R_{b,k_{\rm low}}R_{b+1,k_{\rm high}}$ is regular at
zero, with constant coefficient
\[
L_e=\begin{pmatrix}
0&-\sigma&0\\
\sigma&1&1-e\\
0&1&0
\end{pmatrix},\qquad e=\mathbf1_{k_{\rm high}>0}.
\]
For the upper middle entry of the leading matrix, the inputs
to the higher factor satisfy $y+z=tU$, which cancels the
common constant upper entries of that factor. For the middle
row, first take the sum of the two lower outputs before
dividing by $t$. Its entry on $X$ has leading term $\sigma t^2$.
Its entry on $y+z$ begins with $t$, since the third-row factor
$1+t$ is the only relative linear term. Its entry on $z$ has
leading coefficient $1-e$ at order two, from the difference
of the two relative column differences of the higher factor.
These give the displayed middle row after applying both
divisions by $t$.

The full map $L_e$ surjects onto $X=-\sigma V$ for both
values of $e$. On that plane its action on $(U,V)$ is
\[
T_e(U,V)=(U-eV,U).
\]
The case $e=1$ has determinant one and $T_1^3=-I$.
The case $e=0$ replaces a vector by $(U,U)$. Between two
such rank-one factors, $r$ consecutive $T_1$ factors
annihilate the connecting coefficient exactly when
$r\equiv1\pmod3$.

If there are rank-one factors, consider the cyclic gaps between
them. The leading product is nonzero after some cyclic cut if
all gaps with $r\equiv1\pmod3$ are incident to one rank-one
factor. Indeed, start with that factor, whose full leading
map supplies the entire plane. This avoids the contractions
on both sides of that factor. The remaining contractions are
nonzero. If there are no rank-one factors, subsequence
composition on the plane is invertible. The exact replay
also checks a cyclic product with three vanishing gaps, for
which the leading product vanishes at every pair boundary.

Finally, the common coordinate change applies to every pair.
After taking out the extra $t$ per pair, the total scale is
$\sum_{\rm pairs}(k_{\rm high}+k_{\rm low}+1)>0$.
A nonzero leading product therefore gives a pole in a
matrix entry and rules out the identity.

## Verification

Lean verifies the leading plane, its surjectivity, and the
rotation and reset identities. Exact Laurent arithmetic checks
the leading matrices and products, including a cut that avoids
two vanishing gaps and an example where every pair cut fails.

~~~sh
python3 -B notes/exterior-odd-alternating.py
lake build +Proofs.ExteriorOddAlternating
lake env leanchecker Proofs.ExteriorOddAlternating
~~~
