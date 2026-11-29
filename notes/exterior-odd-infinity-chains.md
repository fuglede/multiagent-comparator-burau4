# Chains of unit rises at infinity

Each interval consists of a positive turn of magnitude $b+1$
followed by one negative unit. Read the magnitudes in matrix
action order. A block starts with a strict fall from a previous
index $p$ to $b<p$, then makes $n$ successive increases by one.
Apply the theorem to a nonempty cyclic list of such blocks.
For example, a fall from 5 to 1 followed by four rises is
one block with $n=4$.

Write $d=1+p-b$ and $s_b=(-1)^{b+1}$. Use the
[varying boundary chart](exterior-odd-infinity-varying.md)
at $X=t^{-1}$. Permute its coordinates to $(U,Y,V)$ with
$Y=-s_b x$. Extract the outgoing sign into the scalar
normalization. The transition from the preceding frame is the
polynomial table
\[
G_{a,d}=
\begin{pmatrix}
1+X^3 & a X^d(1+X)&-X^2(1+X)\\
1-X^4 &0&X^3(1+X)\\
0&a X^d(1+X)&0
\end{pmatrix},
\qquad a=s_b s_p.
\]
A unit rise has $d=0$ and $a=-1$, hence every rise in the
block uses the same matrix $Z=G_{-1,0}$.

Scale $U$ by $X$ at the boundaries of each block, with
$D=\operatorname{diag}(X,1,1)$. At the fall $d\ge2$,
the polynomial matrix $R=G_{a,d}D/X$ has constant output
$(u,u,0)$ on an incoming constant vector $(u,y,v)$.
Its linear $U$ coefficient is
$a\mathbf 1_{d=2}y-v$ and its linear $Y$ coefficient is zero.

For $Z$, the first two coordinates modulo $X^2$ have matrix
$K(1+X)=\left(\begin{smallmatrix}1&-(1+X)\\1&0\end{smallmatrix}\right)$,
independent of the third coordinate. The cube has constant
$-I$ and linear coefficient
$\left(\begin{smallmatrix}-2&1\\-1&-1\end{smallmatrix}\right)$.
This gives the following first two coordinates after $3q$
rises on an input with equal constants $(u,u)$ and linear
terms $(u_1,y_1)$, with $\epsilon=(-1)^q$.
\[
(U_0,Y_0)=\epsilon(u,u),\qquad
(U_1,Y_1)=\epsilon(u_1+qu,y_1+2qu).
\]
The constant $U$ coefficient of $Z^n R$ is
$\epsilon u$ or $-\epsilon u$ for $n=3q$ or $n=3q+2$,
respectively. In these cases undo the boundary scaling $D$
to obtain constant output $(\pm\epsilon u,0,0)$.

For $n=3q+1$, the entire first row of $Z^nR$ has zero
constant coefficient. Divide by one extra $X$ in the block
normalization. In the scaled coordinates the leading output is
\[
  \bigl(\epsilon(a\mathbf 1_{d=2}y-v-(q+1)u),
         \epsilon u,-\epsilon u\bigr).
\]
On the incoming plane $y=-v$, the first coordinate is
$-\epsilon((q+1)u+c v)$, where $c=0$ if $d=2$ and $c=1$
otherwise. Indeed, a fall with $d=2$ changes the magnitude
by one, so $a=-1$. The outgoing first and third coordinates
have positive product whenever $u\ne0$ and $uv\ge0$:
\[
  (q+1)u^2+cuv>0.
\]
Thus all normalized blocks preserve $u\ne0$, $y=-v$, and
$uv\ge0$. Start from $(1,0,0)$. A block contributes Laurent
pole order $n+1$, reduced by one only when $n=3q+1$.
Each resulting order is positive. At the cyclic closure,
the two boundary frames agree and the leading product is
nonzero. The turn transfer works from any rotation of
the admissible signed list. `UnitRiseProfile.of_action_steps`
constructs the grouping directly from a list of strict falls
and unit rises starting at a fall.
[Lean proof](../Proofs/ExteriorOddEndpointChains.lean)

## Verification

~~~sh
lake build +Proofs.ExteriorOddEndpointChains
lake env leanchecker Proofs.ExteriorOddEndpointChains
python3 scripts/tasks lint
~~~

The cyclic smoke check uses magnitudes $5,4,3,2,1$ in
written order, each followed by one negative unit. Both
detection theorems report only `propext`, `Classical.choice`,
and `Quot.sound` in the axiom audit.
