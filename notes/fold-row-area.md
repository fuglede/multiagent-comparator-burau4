# Area normalization for the projective Burau last row

[Task](../tasks/fold-row-area.md) · [Projective-row criterion](fold-projective-row.md)

Use the challenge folding generators \(a=\sigma_3\sigma_1^{-1}\) and
\(b=\sigma_2a\sigma_2^{-1}\). Let \(W(w)=\rho(\operatorname{foldFree}(w))\)
and let \(r(w)\) be its last row. Write the integral Heisenberg image as
\(p(w)=(x_w,y_w,q_w)\), with signed exponent sums \(x_w,y_w\) and central
coordinate \(q_w\). In the convention
\((x,y,q)(x',y',q')=(x+x',y+y',q+q'+xy')\), appending a letter with
vertical increment \(y'\) adds \(xy'\) to the area.

## Exact Laurent normalization

Suppose \(r(w)=(0,0,\lambda)\). The bottom-right entry of
\(W(w)W(w)^{-1}\) shows that \(\lambda\) is a Laurent unit. Therefore
\(\lambda=\pm t^k\) for an integer \(k\). One way to see this is that
minimum and maximum exponents add under multiplication over the
integer domain. An invertible Laurent polynomial has zero support width,
and its sole coefficient is an integer unit.

In the first-order Heisenberg action from `Proofs/Heisenberg.lean`, the
third coordinate of the vector for \(v=(x,y,q)\) is
\(1+\varepsilon f(v)\), where \(f(v)=-x-2xy+4q\) and
\(t=-1+\varepsilon\). Taking the last row of that action gives
\[
\lambda(-1+\varepsilon)(1+\varepsilon f(v))
  = 1+\varepsilon f(p(w)v).
\]
Taking \(v=1\) gives constant coefficient one and linear coefficient
\(f(p(w))\) for \(\lambda\). Taking \(v=p(a)\) gives
\(f(p(w)p(a))-f(p(w))=-1-2y_w=f(p(a))=-1\), so \(y_w=0\).
Taking \(v=p(b)\) similarly gives \(2x_w=f(p(b))=0\).
Thus the linear coefficient is \(4q_w\). A Laurent monomial with
constant coefficient one at \(-1\) has linear coefficient \(-k\),
so \(k=-4q_w\) and the sign is positive. This proves
\(\lambda=t^{-4q_w}\).

If \(r(u)\) and \(r(v)\) are projectively equal, the quotient
\(uv^{-1}\) has both last-row zeros. Its two signed exponent sums
vanish, so \(x_u=x_v\) and \(y_u=y_v\). The Heisenberg law then gives
\(q_{uv^{-1}}=q_u-q_v\). Multiplying its stabilized row by \(W(v)\)
gives \(r(u)=t^{-4(q_u-q_v)}r(v)\). Conversely, equality after scaling
both rows by their Laurent units implies equality of the cross products.
Thus the projective comparison is equivalent to
\[
t^{4q_u}r(u)=t^{4q_v}r(v).
\]

## Sieve and exact replay

The canonical coset representatives are those from the landed
projective-row task. They omit words starting with `Ba` or `aBA` in
`aAbB` notation. Each shortest representative still lies in the
corresponding half-ball. The same half-ball deduction applies to the
new keys. [Canonicalization and half-ball deduction](fold-projective-row.md)

At \(t=3\) modulo 65,521 the key uses both signed exponent sums and all
three entries of the area-normalized last row. Appending a letter
multiplies by its specialized generator matrix and the factor
\(3^{4xy'}\). The program precomputes these adjusted matrices for the
allowed horizontal positions and letters, so the enumeration propagates
normalized rows directly.

The key is packed and mixed into a shard index and a stored fingerprint.
Equal keys always produce the same shard and fingerprint. Truncation
can add pairs but preserves every equal key. For each fingerprint pair,
reconstruct the two words and compare the ordinary projective cross
products at \(t=5\) modulo 1,000,000,007. Reuse the landed Laurent replay
on any pairs surviving both tests. The radius-six calibration also
compares the full set of emitted pairs against an independent exact
Laurent enumeration of the area-normalized keys.

| Enumeration | Half-radius | Rows | Fingerprint pairs | Pairs surviving the second modulus |
| --- | ---: | ---: | ---: | ---: |
| Unpruned | 6 | 1,457 | 179 | 179 |
| Canonical | 15 | 25,509,168 | 35 | 0 |
| Canonical | 19 | 2,066,242,608 | 1,950,877 | 0 |
| Canonical | 20 | 6,198,727,824 | 17,508,819 | 0 |

At radius six, all 179 pairs have equal area-normalized Laurent rows
and are peripheral coset collisions with trivial candidate commutator.
The radius-20 canonical run excludes non-peripheral double-zero rows
through reduced length 40. For integral identity matrices the existing
parity argument and peripheral-power detection extend the exclusion
through reduced length 41. The finite enumeration is external exact
computation. The radius-20 run took 7 minutes 36 seconds.

Use an existing empty scratch directory for each run. A single group
stores eight bytes per representative until shard processing, so the
radius-19 command needs about 16.6 GB of scratch disk space. The two
radius-20 groups each need about 24.8 GB at peak.

```sh
mkdir -p .lake
run=$(mktemp -d "$PWD/.lake/area-row-replay.XXXXXX")
mkdir "$run/full6" "$run/r15" "$run/r19" "$run/r20"
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic notes/fold-row-area.cpp -o "$run/search"
"$run/search" 6 4 2 "$run/full6" full > "$run/pairs6" 2> "$run/counts6"
python3 notes/fold-row-area.py "$run/pairs6" --radius 6
"$run/search" 15 6 1 "$run/r15" > "$run/pairs15" 2> "$run/counts15"
python3 notes/fold-projective-row.py "$run/pairs15" --expected 0
"$run/search" 19 8 1 "$run/r19" > "$run/pairs19" 2> "$run/counts19"
python3 notes/fold-projective-row.py "$run/pairs19" --expected 0
"$run/search" 20 9 2 "$run/r20" > "$run/pairs20" 2> "$run/counts20"
python3 notes/fold-projective-row.py "$run/pairs20" --expected 0
grep '^total' "$run/counts6" "$run/counts15" "$run/counts19" "$run/counts20"
```

## Lean verification

`Proofs/Heisenberg.lean` checks the vanishing signed exponents and the
linear coefficient of the last entry. `Proofs/RowAreaNormalization.lean`
checks the Laurent monomial formula, the equality of the two signed
exponents under projective comparison, and the normalized-row equivalence.
The checked half-ball and parity reduction is
`Burau4.SingleEntry.kernel_word_eq_one_of_row_ball`; the finite input to
that reduction is the external exact computation above.

```sh
./scripts/check
lake env leanchecker Proofs.RowAreaNormalization
lake env lean --stdin <<'LEAN'
import Proofs.RowAreaNormalization
#print axioms Burau4.Heisenberg.evalJet_last_entry_of_row_zero
#print axioms Burau4.SingleEntry.last_entry_of_row_zero
#print axioms Burau4.SingleEntry.signed_exponents_eq_of_sameProjectiveRow
#print axioms Burau4.SingleEntry.sameProjectiveRow_iff_areaNormalizedRow_eq
LEAN
```
