# The first signed-height pairing derivative

Write a folding word in height form

\[
W=\prod_{i=1}^r (b^{h_i}a^{m_i}b^{-h_i})\,b^e.
\]

The powers of the HNN generator \(c=b^{-1}ab\) have the same
form with their height lowered by one. Moving each \(b\)-power
to the right gives this form for any written folding word.

Let \(P(W)\) be the \((0,0)\) entry in the normalized frame.
The original first outer pairing is \(-(1+t)P(W)\).
A zero requires \(e=\pm1\) from the specialization at \(t=-1\).
In these two cases the coefficient of \(\epsilon\) in
\(P(W)(-1+\epsilon)\) is respectively

\[
e=1:\quad 4\sum_i m_i h_i(1-h_i^2),\qquad
e=-1:\quad -4\sum_i m_i h_i(h_i+1)(h_i+2).
\]

Both formulas are Lean theorems. The normalized matrix for
\(a^m\) has constant term the identity and derivative
\(m\operatorname{diag}(1,-1,0)\). In the derivative of an
individual pivot the contributions from both stable powers
cancel since their product is the identity. Thus the
derivative is the sum of conjugated diagonal derivatives.
The specialized first row of \(b^h\) and first column of
\(b^{e-h}\) give the two cubic polynomials. The final
\(b^e\) contributes zero since its first entry vanishes
identically for these two exponents.

For example, if \(e=1\), all \(h_i\le0\), all \(m_i\ge0\), and
some \(h_i\le-2\) has \(m_i>0\), every summand is nonnegative
and at least one is positive. Lean proves that the original
pairing is then nonzero for any number of pivots. The
condition can vanish for mixed signed exponents or if every
pivot has height \(-1,0,1\).

```sh
lake build Proofs.OuterPairingJet
(ulimit -s unlimited && lake env leanchecker Proofs.OuterPairingJet)
python3 -B notes/fold-first-pairing-jet.py
```

The exact replay checks 610 signed-height examples by
multiplying original Artin matrices and computing the coefficient
of \(\epsilon^2\) in the original pairing. The two Lean
theorems use `propext`, `Classical.choice`, and `Quot.sound`.
