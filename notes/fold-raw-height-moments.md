# Four raw height moments of a kernel word

For labels \((h_i,m_i)\), write the folding word with stable
exponent zero as
\[
W=\prod_i b^{h_i}a^{m_i}b^{-h_i},
\qquad
R_k=\sum_i m_i h_i^k .
\]
If its integral Burau matrix is the identity, then
\(R_0=R_1=R_2=R_3=0\). Lean proves the four equations and
their consequence for any list of at most four distinct
heights covering the pivots.

The Heisenberg quotient has coordinates \((R_0,0,-R_1)\).
In the normalized frame, the derivative at \(t=-1\) of
the first diagonal entry is \(R_0-6R_2-4R_3\).
The derivative of the third diagonal entry is exactly
\(8R_3\). This follows by writing the specialized stable
matrix to power \(h\) as
\[
\begin{pmatrix}
1-h^2&-2h-h^2&-2h-2h^2\\
2h-h^2&1-h^2&2h-2h^2\\
h^2-h&h^2+h&1+2h^2
\end{pmatrix}
\]
and conjugating the derivative of \(a^m\). In the
third diagonal entry of a single pivot this gives
\(8mh^3\). Summing the pivot derivatives and setting
them to zero gives the last two conditions.

For a list of \(n\le4\) distinct heights, group the pivot
exponents into signed totals \(w_1,\ldots,w_n\).
The first \(n\) equations pair those totals with the
successive powers \(h_i^k\), \(0\le k<n\). The resulting
Vandermonde matrix has nonzero determinant, so every
height total vanishes. For example, if the original
path ascends and then descends and has at most one nonzero
pivot at each height in either direction, these conditions
force the descending labels to cancel the corresponding
ascending labels in reverse order.

At five heights the first four raw equations allow a
nontrivial weight vector. The replay checks the explicit
height labels \(0,1,2,3,4\) with exponents \(1,-4,6,-4,1\).
All four moments vanish and the exact Artin matrix differs
from the identity.

```sh
lake build Proofs.HalfTurnMoments
(ulimit -s unlimited && lake env leanchecker Proofs.HalfTurnMoments)
python3 -B notes/fold-raw-height-moments.py
```

The replay verifies both derivatives against 321 original
Artin matrices. The raw moment and height-total theorems
use `propext`, `Classical.choice`, and `Quot.sound`.
