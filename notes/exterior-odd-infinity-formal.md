# Lean detection at infinity for alternating adjacent magnitudes

The endpoint argument from proposal exterior-odd-infinity
at commit a2983d2 is now checked from the original Laurent
turn matrices through to a folding word. The input is a
nonempty cyclic list alternating positive magnitudes $b+1$
and $b+2$, with each positive turn paired with an odd run
of negative unit turns. Every run can have a different length.
The cyclic syllable hypothesis and the actual turn list enforce
admissibility.

The public theorem is
*Burau4.ExteriorOddEndpoint.alternating_fold_ne_one_of_rotation*.
It accepts any cyclic rotation of the displayed turn list.
The matrix theorem *alternating_raw_ne_one* accepts a
nonempty list of pairs of odd run parameters, with no
bound on their number or magnitudes.
[Detection theorem](../Proofs/ExteriorOddEndpoint.lean)

## Polynomial calculation

Write $X$ for the polynomial parameter after reversing the
Laurent variable. The two upper rows start from
$(1-X^4,1+X^3)$ and $(1+X^3,1-X^2)$, respectively.
The repeated pair acts by a polynomial two-dimensional
matrix whose columns each sum to one. If the input row is
$(p,q)$, the difference of its two entries is multiplied
by $X^3$. Induction proves the two column-difference
identities and the constant and linear coefficients.

For a higher interval with run length one, the next pair
matrix has zero constant part. Lean checks division by
$X$ and the resulting constant matrix. For a longer
run the constant matrix comes from multiplication directly.
On the plane $(X_{\rm coord},U,V)=(-sV,U,V)$, where
$s=(-1)^{b+1}$, the two resulting actions on $(U,V)$ are
$(U,U)$ and $(-U,0)$. Induction shows that the $U$
coordinate survives every product starting at $(1,0)$.
[Polynomial calculation](../Proofs/ExteriorOddEndpointPolynomial.lean)

## Laurent interpretation and closing the word

The eigenframe comes from the exact odd-run identities
in the preceding Laurent leading-products proposal. The
common chart for both adjacent magnitudes after reversal is
$(x,y,z)=(X^b X_{\rm coord}, XU-V,V)$ in eigen-coordinates.
Lean checks its determinant and the two exact intertwining
equations with the polynomial factors. An interval with
$2k+1$ negative units contributes scale $2k+1$.
[Frame calculation](../Proofs/ExteriorOddEndpointFrame.lean)

At most one parameter is divided out per pair. Two intervals
contribute at least two before division, so every nonempty
closed product has positive total scale. The nonzero leading
matrix then contradicts the identity. Finally the existing
signed-syllable transfer relates the result to the folding
matrices used by the challenge.

## Verification

~~~sh
lake build +Proofs.ExteriorOddEndpoint
lake env leanchecker Proofs.ExteriorOddEndpoint
python3 scripts/tasks lint
~~~

The main theorem uses only the axioms permitted by the
challenge Comparator configuration.
