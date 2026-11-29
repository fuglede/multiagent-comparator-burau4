# Varying positive magnitudes at infinity

Let $m_i=b_i+1$ be the positive magnitude of interval $i$ in
action order and let its negative unit run have length $2k_i+1$.
Define the incoming cost of an interval by
\[
d_i=1+m_{i-1}-m_i+3k_i.
\]
The theorem covers every admissible nonempty cyclic list with
$d_i\ge0$ and $k_i$ odd at each zero cost. In particular the
positive magnitudes may vary, and arbitrarily many successive
rises can occur at the bound $m_i=m_{i-1}+1+3k_i$.

In the reversed eigenframe with parameter $X=t^{-1}$, use the
boundary chart $(x,y,z)=(X^{b_i-1}x_{\rm coord},U-V,V)$
after interval $i$. The Laurent interpretation gives a polynomial
matrix after extracting scale $2k_i+1$. The constant matrix
acts by
\[
(x',U',V')=(-U,\ s_iU-e_i x,\ -e_i x),
\qquad s_i=(-1)^{b_i+1},\quad e_i=\mathbf 1_{d_i=0}.
\]
Here $x$ denotes the coordinate $x_{\rm coord}$ in the
incoming boundary frame. The leading first coordinate follows
from the constant upper row, and the $e_i$ term comes from
the incoming monomial of degree $d_i$.
[Exact Laurent interpretation](../Proofs/ExteriorOddEndpointFrame.lean)

At a zero cost the jump is $1+3k_i$, which is even because
$k_i$ is odd. Thus $s_i=s_{i-1}$. The condition
$U\ne0,\ -s_{i-1}xU\ge0$ survives the leading action:
\[
-s_i x'U'=U^2+e_i(-s_i xU)>0.
\]
This gives $U'\ne0$ and the outgoing inequality. Starting
from $(0,1,0)$ yields a nonzero leading matrix for every
product. The extracted scales are positive, and the two
boundary frames agree at the cyclic closure.
[Invariant and cyclic proof](../Proofs/ExteriorOddEndpointVarying.lean)

The Lean hypotheses are recorded by *RiseProfile*. Each
constructor records the preceding and outgoing magnitude
indices and the incoming cost as a natural number. The
cyclic theorem also accepts any rotation of the turn list.
For example, positive magnitudes 1 and 5 with both negative
runs of length 3 give incoming costs 8 and 0 in action
order. This is an admissible instance with a rise at the
bound. The Lean smoke check uses alternating generators with
syllable signs $(+,+,+,-,-,-,-,+)$ and signed turn list
$((5,\mathrm{false}),(1,\mathrm{true})^3,(1,\mathrm{false}),(1,\mathrm{true})^3)$,
where the superscript denotes repetition.

## Verification

~~~sh
lake build +Proofs.ExteriorOddEndpointVarying
lake env leanchecker Proofs.ExteriorOddEndpointVarying
python3 scripts/tasks lint
~~~

The axiom audits of the raw and cyclic theorems report
`propext`, `Classical.choice`, and `Quot.sound`.
