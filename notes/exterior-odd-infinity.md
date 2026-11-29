# Odd negative unit runs at infinity

Use the [odd-run intervals](exterior-odd-unit-trace.md)
$F_i=H^{a_i}QJ^{2k_i+1}$ in action order, with $a_i\ge-1$ and
$k_i\ge0$. The signed turn transfer applies when $\sum k_i$
is even.

Every nonempty product with weights alternating between $b$
and $b+1$ has a matrix-entry pole at infinity after a change
of basis. Both types of interval can have arbitrary odd run
lengths. The expansion also gives a matching test for
arbitrary weights and a two-dimensional test for isolated
zero-cost rises.

## Coefficients at infinity

Set $v=t^{-1}$ and use the $H$ eigenbasis without the
diagonal conjugation used at zero. Normalize $F=H^aQJ^{2k+1}$
by $R=v^{a+5+3k}D_a C O_k$, or equivalently
\[
R=(-1)^{a+1}(1+v)v^{2k+1}\overline F .
\]
With $s=(-1)^a$ its entries have the form
\[
R=\begin{pmatrix}
0&-v^a\xi&-v^a\xi'\\
0&s\eta&s\eta'\\
-v^{1-a+3k}(1+v)&0&0
\end{pmatrix}.
\]
All four series are $1+O(v^2)$. Their column differences
are exact.
\[
\xi'-\xi=v^{3k+3}(1+v),\qquad
\eta'-\eta=-v^{3k+2}(1+v).
\]

For $k=0$, the four series in order are
$1-v^4,1+v^3,1+v^3,1-v^2$, from the exact matrix $C O_0$.
For $k>0$ the upper two rows multiply on the right by
$v^{3k}B^k$. In the decomposition
\[
B=P+t^3E,\quad
P=\binom{1}{-1}(1-t+t^2,-t+t^2),\quad
E=\begin{pmatrix}0&0\\1&1\end{pmatrix},
\]
one has $P^2=P,\ E^2=E,\ EP=0$. The constant of $v^{3k}B^k$
is $E$, and its linear term is
$\binom{1}{-1}(1,1)$. This follows from
$B^k=P+t^{3k}E+\sum_{j=1}^{k-1}t^{3j}PE$.
The row $(1,1)$ is fixed by $E$ and kills the linear term.
Also $B(e_2-e_1)=e_2-e_1$ in this two-dimensional block,
which proves the two difference identities.

The same cyclic trace paths as at zero place states 1 and
3 on disjoint edges. For the edge $i-1\to i$, the order
increment and sign relative to the all-2 path are
\[
\Delta_i=1+a_{i-1}-a_i+3k_i,\qquad (-1)^{a_{i-1}+a_i}.
\]
Let $e$ be the minimum total increment and $c$ the sum
of signs of the matchings attaining it, including the
empty matching when it attains the minimum. The highest
candidate degree in the unscaled trace is
$\sum_i(2k_i+1)-e$ with coefficient $(-1)^n c$ for $n$
intervals. The coefficient follows by removing the
normalization signs and the all-2 path signs. If $c\ne0$,
the trace has a pole, since $e\le0$.

## Isolated zero-cost rises

Assume all $\Delta_i\ge0$ and that their zero edges are
pairwise disjoint. Group each factor with $\Delta_i=0$
with its immediate predecessor, and keep other factors as
singletons. At each boundary after weight $a$ use coordinates
$(X,U,V)=(v^{-a}x,v^{-1}(y+z),z)$. These changes telescope
around the cycle.

For a single factor $i$ with incoming weight $a_{i-1}$,
the matrix between the two frames is
\[
\begin{pmatrix}
0&-v\xi_i&-(\xi'_i-\xi_i)\\
-v^{\Delta_i-1}(1+v)&s_i\eta_i&s_i v^{-1}(\eta'_i-\eta_i)\\
-v^{\Delta_i}(1+v)&0&0
\end{pmatrix}.
\]
In a pair with first and second signs $s_l,s_h$, write
$\delta=\Delta_l>0$ and $d_l=\mathbf1_{k_l=0}$. The pole in
the second matrix's $(2,1)$ entry at $\Delta_h=0$ is cancelled by
the first row of the preceding factor. If $s_l=-s_h$ and
$\delta\ge2$, the whole pair is divisible by $v$ and we
remove one further factor of $v$. The three types of leading
map are as follows, before restricting the incoming plane.

| Group | Output $X'$ | Output $U'$ | Output $V'$ |
| --- | --- | --- | --- |
| Singleton | $0$ | $s_iU-\mathbf1_{\Delta_i=1}X$ | $0$ |
| Pair without the extra division | $0$ | $(1+s_ls_h)U-s_h\mathbf1_{\delta=1}X$ | $0$ |
| Pair after the extra division | $-s_l U$ | $U-s_h\mathbf1_{\delta=2}X+d_l V$ | $U$ |

For the last line the constant $U$ coefficient of the product
vanishes. Its linear $U$ coefficient is $1$, from the factor
$1+v$ in the third row of the second interval. The $V$
coefficient uses the quadratic column difference of the first
interval, hence it is $d_l$. The removed scale over the
cycle is $\sum_i(2k_i+1)$ minus at most one per pair, so it is
strictly positive.

All leading outputs lie in $X'=s_{\rm last}V'$.
Substituting $X=s_{\rm previous}V$ makes the table a product
of two-dimensional transfers on $(U,V)$. A nonzero leading
product gives a matrix-entry pole. The table may itself
vanish, for instance for two consecutive copies of the
action-ordered weights $(0,1,1)$ with every $k=0$.

## Every alternating pair survives

Rotate a cycle with alternating adjacent weights to start
with $b$ followed by $b+1$. The incoming increment at each
lower interval is $2+3k_l$, and the increment at the higher
one is $3k_h$. Thus the only zero increments are isolated
and occur at higher intervals with $k_h=0$. These are
exactly the pairs that take the extra division. In each
such pair the previous sign equals $s_h$ and
$\mathbf1_{\delta=2}=d_l$. On the incoming plane the
two $V$ terms cancel, leaving $(U',V')=(U,U)$.

All other factors are singletons with increment at least
two, so their action is $(U',V')=(s_iU,0)$.
The first coordinate therefore survives every step from
$(U,V)=(1,0)$, independently of the run lengths, and the
positive extracted scale detects the product.

## Verification

Lean checks the matching cost, the cancellation of the two
plane contributions, and nonvanishing under arbitrary
compositions of the alternating transfers. The short Laurent
replay checks the input identities, the matching coefficient,
and all group actions. It includes words whose gaps cancel
at the first scale at zero.

~~~sh
python3 -B notes/exterior-odd-infinity.py
lake build +Proofs.ExteriorOddInfinity
lake env leanchecker Proofs.ExteriorOddInfinity
~~~
