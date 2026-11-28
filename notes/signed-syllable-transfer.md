# Signed syllables and the cyclic Laurent block test

[Task](../tasks/signed-syllable-transfer.md)

Use the challenge folding generators \(a=\sigma_3\sigma_1^{-1}\) and
\(b=\sigma_2a\sigma_2^{-1}\). The generator bits `false` and `true`
stand for \(a\) and \(b\). The sign bit in `FreeGroup.mk` is `true`
for a positive letter. A `SignedSyllable` records these two bits and a
natural-number magnitude.

The simultaneous column-vector basis change sends the two folding
matrices to \(H\) and \(THT^{-1}\), where \(T\) is the quarter turn.
`Proofs/SignedUnitWords.lean` checks \(T^4=I\) and
\(H^{-1}=T^2HT^{-2}\) in the integral Laurent ring. Each signed
syllable of magnitude \(n\) has matrix \(F H^n F^{-1}\) in its frame.

| Signed generator | Frame \(F\) |
| --- | --- |
| \(a\) | \(I\) |
| \(b\) | \(T\) |
| \(a^{-1}\) | \(T^2\) |
| \(b^{-1}\) | \(T^{-1}\) |

When neighboring syllables use different generators, their frames
satisfy \(F_i^{-1}F_{i+1}=T\) or \(T^{-1}\). The cyclic theorem requires
alternation across the last-to-first edge too. Conjugating by the
inverse of the first frame makes that edge the final factor. The
changed-basis product becomes

\[
H^{n_1}T^{\delta_1}\cdots H^{n_k}T^{\delta_k},
\qquad \delta_i\in\{1,-1\},\quad F_{k+1}=F_1.
\]

`Burau4.CubePingPong.rho_signedSyllables_eq_one_iff` formalizes the
identity equivalence in both directions for arbitrary magnitudes and
signs in a cyclically alternating list. `signedSyllableTurns` records
the magnitudes and turns in written matrix order. Its turn bit is
`true` for \(T^{-1}\).

When every magnitude is one, these factors are the existing signed
unit blocks. `Burau4.CubePingPong.alternatingUnitWord_ne_one` applies
the checked product theorem directly to `FreeGroup.mk`. It requires at
least two letters and alternation including the cyclic edge. The
transfer lets larger-power matrix tests use the same folding-word
conventions. The nonidentity conclusion here is for unit magnitudes.

## Verification

```sh
lake build Proofs.SignedUnitWords
lake env leanchecker Proofs.SignedUnitWords
lake env lean --stdin <<'LEAN'
import Proofs.SignedUnitWords

#print axioms Burau4.CubePingPong.rho_signedSyllables_eq_one_iff
#print axioms Burau4.CubePingPong.alternatingUnitWord_ne_one
LEAN
./scripts/check
```

The Lean toolchain is pinned to 4.36.0. Both declarations depend only
on `propext`, `Classical.choice`, and `Quot.sound`.
