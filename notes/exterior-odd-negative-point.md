# Odd-run detection at the negative rational point

For an interval with positive magnitude \(m_i\) and negative
unit-run length \(2k_i+1\), use incoming cost
\[
d_i=1+m_{i-1}-m_i+3k_i.
\]
At \(t=-10\), an interval with \(k_i\) odd can have any
incoming cost. An interval with \(k_i\) even needs \(d_i\ge1\).
A nonempty cyclic folding profile satisfying these conditions
has nonidentity Burau image.

## Sign and shared estimates

Use the [rational transfer](exterior-odd-positive-point.md)
with inverse parameter \(z=1/t\), radius \(x=1/10\), and
\(s_i=(-1)^{m_i}\). The coupling at \(z=-x\) is
\[
s_i s_{i-1}(-x)^{d_i}=-(-1)^{k_i}x^{d_i}.
\]
This follows by adding the signed exponents.
Consequently the coupling is at least \(-x\) under the stated
condition. The Laurent chart keeps all \(d_i\) as signed integers.

For the first two row coefficients, let \((u,v)\) be an
evaluated row divided by \(1+z\). In the row recursion,
the difference \(u-v\) is multiplied by \(z^3\), and the
second entry changes by \((u-v)(z-z^2)\).
The quantity \(|v-1|+|u-v|\) cannot increase, since
\[
|z-z^2|+|z^3|\le 1 \qquad (z=\pm1/10).
\]
Both base rows have this quantity at most \(1/8\).
The two first coefficients used by the transfer therefore
lie between \(7/8\) and \(9/8\).

In the shared cone \(U>0,\ 0\le Y\le 2U,\ |V|\le U\),
the signed higher-order coefficients have absolute values
at most \(1/100\) and \(1/1000\). For coupling \(r\ge -1/10\),
the new first coordinate satisfies \(U'\ge 133U/200\).
The second lies between \(437U/500\) and \(563U/500\).
The relation \(V'=rY\) gives \(V'\ge -U/5\) and
\(U'-V'\ge 173U/200\). The cone and strict growth relative
to the Laurent normalization follow as at the positive point.
[Shared Lean proof](../Proofs/ExteriorOddRationalPoint.lean)

Lean derives the sign identity and applies the shared proof
to the negative point. The exported positive-point statements
use the same estimates and retain their signatures.
[Negative point and cyclic transfer](../Proofs/ExteriorOddNegativePoint.lean)

The negative-point smoke check uses positive magnitudes
\(1,6,2,3\) and run indices \(2,1,2,1\) in action order.
The rise from 1 to 6 has cost \(-1\) and changes magnitude
parity. Its coupling at the negative point is 10. The
positive-point profile from its original note was also
rechecked through the shared proof.

## Verification

~~~sh
lake build +Proofs.ExteriorOddNegativePoint
lake env leanchecker Proofs.ExteriorOddRationalPoint
lake env leanchecker Proofs.ExteriorOddNegativePoint
python3 scripts/tasks lint
~~~

Both kernel replays passed. The sign identity and both
cyclic theorems use only the challenge's permitted axioms.
