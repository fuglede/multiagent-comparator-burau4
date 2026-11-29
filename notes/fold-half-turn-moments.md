# Centered height moments of half-turn words

Write
\[
W=\left(\prod_i b^{h_i}a^{m_i}b^{-h_i}\right)b^e
\]
and let \(\iota\) invert the two generators in written order.
The signed stable exponent of \(W\iota(W)\) is zero.
Its height labels consist of the original list followed by
\((e-h_i,-m_i)\) in the same order.

For \(k=1,3\), put
\[
M_k(W)=\sum_i m_i(2h_i-e)^k .
\]
A kernel half-turn square forces both \(M_1(W)=0\) and
\(M_3(W)=0\). Equivalently, trace one for the odd matrix of \(W\)
forces these equalities. Lean verifies both statements.

## Derivation

The Heisenberg image of a height-labelled pivot has coordinates
\((m,0,-hm)\). Thus the area of the square is \(-M_1(W)\).
The checked first jet of the original Burau matrix forces that
area to vanish when the square is a kernel word.

In the normalized frame the first-entry derivative at \(t=-1\)
of any word of signed stable exponent zero is
\(\sum_i m_i F(h_i)\), where \(F(h)=1-6h^2-4h^3\).
This is the height-zero instance of the matrix derivative
calculation for [signed-height pairings](fold-first-pairing-jet.md).
The derivative for the square is consequently
\[
\sum_i m_i\bigl(F(h_i)-F(e-h_i)\bigr)
=-M_3(W)-3e(e+2)M_1(W).
\]
A kernel square has zero derivative, which gives the second
moment condition after the area condition.

For example, the labels \((1,2),(2,-1)\) with \(e=0\) give
\(M_1=0\), \(M_3=-48\). The labels
\((1,1),(-1,1),(1,-1),(-1,-1)\) with \(e=0\) have both moments
zero, and exact Laurent multiplication detects their square.

## Use in the reflection search

With zero-based reflection index, color one contributes
\(a^{(-1)^j}\), color two contributes \(b^{-(-1)^j}\), and
color zero contributes no free letter to \(W\).
Thus the two moments can be calculated before the finite-field
trace. A running prefix of this spelling stores the stable
height and the four raw sums \(\sum m_i h_i^j\), \(j=0,1,2,3\).
For a fixed suffix, translating its heights by the final prefix
height and using the binomial formula produces the two centered
moments without revisiting the letters.

```sh
lake build Proofs.HalfTurnMoments
(ulimit -s unlimited && lake env leanchecker Proofs.HalfTurnMoments)
python3 -B notes/fold-half-turn-moments.py
```

The original Artin replay verifies the quadratic coefficient of
the original pairing for 362 half-turn words. The kernel and
trace-one theorems use `propext`, `Classical.choice`, and
`Quot.sound`.
