# Odd-run detection at the positive rational point

Let $m_i=b_i+1$ be the positive magnitude of interval $i$
in action order. Its negative unit run has length $2k_i+1$.
Define the incoming cost by
\[
d_i=1+m_{i-1}-m_i+3k_i .
\]
A nonempty cyclic profile is detected at $t=10$ when $d_i\ge1$
at every change of magnitude parity. Magnitudes of the same
parity can make arbitrarily large jumps with arbitrary incoming
cost. All odd run lengths are allowed.

## The rational transfer

Use the [varying Laurent boundary frame](exterior-odd-infinity-varying.md),
now with the coupling exponent $d_i$ kept as a signed integer.
Evaluate the reversed parameter at $X=1/10$, and write $x=1/10$.
Use coordinates $(U,Y,V)$ with $Y=-s_i x_{\rm coord}$ and
$s_i=(-1)^{m_i}$. Extract the outgoing sign and divide out
the common factor $1+x$. The action of a normalized interval is
\[
(U',Y',V')=
\left(\eta_i U+r_iY-c_iV,\quad \xi_i U+g_iV,\quad r_iY\right),
\]
where $r_i=s_i s_{i-1}x^{d_i}$,
$c_i=x^{2+3k_i}$, and $g_i=x^{3+3k_i}$.
The coefficients $\xi_i$ and $\eta_i$ are the first
entries of the two normalized rows from the endpoint calculation.
Their base rows at $x=1/10$ lie in $[9/10,1]$.
Each recurrence updates them with convex combinations, since
$x-x^2+x^3$ and $x-x^2$ lie in $[0,1]$.
Hence every $\xi_i,\eta_i$ lies in $[9/10,1]$.

## The invariant and the cyclic product

Start from $(1,0,0)$ and preserve
\[
U>0,\qquad 0\le Y\le2U,\qquad -U\le V\le U.
\]
The condition on magnitude parity guarantees $r_i\ge-1/10$.
Together with $c_i\le1/100$ and $g_i\le1/1000$, this gives
\[
U'\ge \frac{69}{100}U,\qquad
\frac{899}{1000}U\le Y'\le\frac{1001}{1000}U.
\]
Also $V'\ge-U/5$ and $U'-V'\ge89U/100$. Thus every step
preserves the inequalities. In particular, it satisfies
$U'>x^{2k_i+1}U$.

The exact Laurent interpretation identifies the normalizing
scalar of interval $i$ with $(-x)^{2k_i+1}$. The boundary
frames telescope, and the common frame at the cyclic closure
has nonzero determinant. An identity product would force
the normalized matrix to be the scalar matrix with first
entry $(-x)^{\sum_i(2k_i+1)}$. The strict lower bound on the
first coordinate of the product applied to $(1,0,0)$
rules this out.
[Lean proof and cyclic transfer](../Proofs/ExteriorOddPositivePoint.lean)

An example in action order, with entries $(m_i,k_i)$, is
\[
(10,4),(4,1),(7,2),(1,1),(15,4),(9,1),(12,2),(6,1).
\]
The jump from 1 to 15 has incoming cost $-1$ and preserves
magnitude parity. The two changes of parity have cost 4.
In a separate Lean check, the first-order coordinates at
$t=-1$ match the empty product on this example. The rational
cone detects its associated cyclic folding word.

## Verification

~~~sh
lake build +Proofs.ExteriorOddPositivePoint
lake env leanchecker Proofs.ExteriorOddPositivePoint
python3 scripts/tasks lint
~~~

The raw and cyclic detection theorems use only
`propext`, `Classical.choice`, and `Quot.sound`.
