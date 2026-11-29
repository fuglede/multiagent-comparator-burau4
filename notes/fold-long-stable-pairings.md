# Nonzero outer pairings for long stable runs

Use the normalized folding matrices \(A,B\). Consider the
first-axis pairing of
\[
 B^{n_0} A^{m_1} B^{n_1}\cdots A^{m_k}B^{n_k},
\]
where \(k\ge1\) and none of the exponents are zero. This
form applies after replacing \(c=b^{-1}ab\), combining
adjacent powers, and removing endpoint powers of \(A\),
which scale the pairing by units.

Put \(\lambda=-t\), \(D=2+t+t^{-1}\), and let \(N_\sigma\)
be the cleared spectral projectors for \(B\), with
\(DB^n=\sum_{\sigma=0,\pm1}\lambda^{\sigma n}N_\sigma\).
The projectors and their power identities are given by
the [two-pivot expansion](fold-two-pivot-pairing.md).
For all entries the degrees of the two nonzero-weight
projectors are as follows.

\[
 \deg N_+=\begin{pmatrix}0&1&1\\-1&0&0\\0&1&1\end{pmatrix},
 \qquad
 \deg N_-=\begin{pmatrix}0&-1&0\\1&0&1\\1&0&1\end{pmatrix}.
\]

Every entry of \(N_0\) has top degree one. When \(|n|\ge3\),
the term \(\lambda^{\operatorname{sgn}(n)n}N_{\operatorname{sgn}(n)}\)
strictly dominates the other two in each entry of \(DB^n\).

## When the dominant products survive

Write
\[
 H_{\sigma\tau}(m)
 =(N_\sigma A^mN_\tau)_{00}
 =\sum_{i=0}^2 (N_\sigma)_{0i}(N_\tau)_{i0}\lambda^{a_i m},
 \qquad (a_0,a_1,a_2)=(-1,1,0).
\]
For \(\sigma,\tau\in\{1,-1\}\), the coefficient at the
maximum of the three displayed degrees always survives
except in the following cases.

| Consecutive stable signs | Pivot exponents giving zero |
| --- | --- |
| Equal signs | \(-1,1\) |
| Positive, negative | \(-2\) |
| Negative, positive | \(2\) |

In those cases the whole overlap is zero. The degree table
gives a unique largest summand at \(|m|=3\), which remains
unique as the magnitude increases. For the four remaining
values \(-2,-1,1,2\), the replay checks the three summands
as Laurent polynomials. The dominant projector degree
matrices split as row offsets plus column offsets, as also
follows from rank one. Thus the degree optimization in the
dominant product separates over the individual pivots. Its
first entry is the product of the overlaps after removing
the common stable powers of \(\lambda\), since the two
nonzero-weight projectors have first entry one.

Consequently the pairing is nonzero whenever every stable
power has magnitude at least three and every pivot avoids
the listed exceptions. Indeed the dominant-projector product
attains the maximum possible degree over all coordinate
choices. With any lesser stable spectral term at a fixed
coordinate choice the degree drops strictly, so it cannot
cancel that term. This holds for any number of pivots.

The same conclusion applies if the signs of all pivot
exponents reversed avoid the exceptions. Conjugating by
\(\operatorname{diag}(1,1,-t)\) after Laurent inversion
preserves \(B\) and sends \(A\) to \(A^{-1}\). The first
entry is unaffected by this diagonal conjugation.

## General spectral bounds

For \(x_\sigma=(N_\sigma)_{00}\), rank one gives the exact
contribution for a sequence of chosen stable projectors:
\[
 \lambda^{\sum_{i=0}^k\sigma_i n_i}
 \frac{\prod_{j=1}^k H_{\sigma_{j-1}\sigma_j}(m_j)}
      {\prod_{j=1}^{k-1} x_{\sigma_j}}.
\]
An overlap equal to zero drops the entire sequence. For
every other transition its top or bottom degree and its
leading coefficient follow from the exact three-summand
formula. Here \(x_0=t+t^{-1}\) and \(x_+=x_-=1\), so the
leading coefficient of every denominator is one at either
Laurent end.

Keeping the greatest degree reached at each of the three
current projector indices yields the potential extreme.
Sum the signed coefficients for tied degrees, including a
zero sum at the potential degree. At the end the result is
the exact coefficient at the potential extreme of the
cleared pairing. This gives a linear number of transitions
in the number of pivots at each Laurent end.

For \(n=(-3,2,1,1)\), \(m=(-2,-2,-1)\), the signed stable
sum is one and Britton reduction leaves five stable steps.
The potential coefficients at both ends are zero. Direct
Laurent multiplication gives 21 terms after clearing the
four denominators, and original Artin multiplication
confirms the nonzero pairing.

The long-run statement and the bounds are paper proofs.
The replay checks the spectral formulas, 150 long-run
examples, 180 two-sided bounds, and 25 original Artin
pairings.

```sh
python3 -B notes/fold-long-stable-pairings.py
```
