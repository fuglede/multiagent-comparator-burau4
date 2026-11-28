# Nielsen invariance of the Burau kernel test

[Task](../tasks/nielsen-kernel-invariance.md)

Write $a=\sigma_3\sigma_1^{-1}$ and $b=\sigma_2a\sigma_2^{-1}$ in the
challenge's column-vector convention. In `FreeGroup Bool`, the
`false` and `true` generators map to $a$ and $b$, respectively.

## Lean proof

- The braid mirror $m$ inverts each Artin generator. Checking the three
  generator matrices gives $\rho(m(x))=D\overline{\rho(x)}D^{-1}$,
  where $D=\operatorname{diag}(1,t,t^2)$ and the bar replaces $t$ with
  $t^{-1}$ entrywise. The mirror is an involution, so it preserves the
  identity-matrix test in both directions.
- The conjugation identities checked in `Proofs/FoldKernel.lean` give
  $(a,b)\mapsto(a,a^{-1}b)$ via $\sigma_1$ and
  $(a,b)\mapsto(b,ba^{-1}b)$ via $\sigma_2$. The first substitution's
  inverse sends $b$ to $ab$. The mirror gives $(a^{-1},a^{-1}ba^{-1})$.
  Following the mirror by two substitutions $b\mapsto ab$ and then
  conjugating by $a^{-1}$ gives $(a^{-1},b)$. For the swap, first apply
  the shear $b\mapsto a^{-1}b$ twice and conjugate by $a$. This gives
  $(a,a^{-1}ba^{-1})$. Applying the middle-generator conjugation gives
  $(b,a^{-1})$, and then inverting the first free generator gives $(b,a)$.
- `Burau4.Nielsen.reword_ker` proves preservation under any finite list
  of the two left shears, inversion of the first generator, and the swap.
  `reword` applies the moves in list order.

The argument adapts the companion `burau4lean` project's
`Burau4/Nielsen.lean` to the challenge's inverse generators and left
shears.

## Worked example

The cube-substitution injectivity theorem from `Proofs/LongSyllables.lean`
detects the commutator of $a^3$ and $b^3$. Applying $b\mapsto ab$ gives
the commutator of $a^3$ and $(ab)^3$. Its reduced word has syllables of
length one. The theorem `Burau4.Nielsen.detects_sheared_cube_commutator`
uses invariance to prove that this word still has nonidentity Burau
matrix.

## Verification

```sh
lake build Proofs.NielsenExample
lake env lean --stdin <<'LEAN'
import Proofs.NielsenExample

#print axioms Burau4.Nielsen.mirror_ker
#print axioms Burau4.Nielsen.reword_ker
#print axioms Burau4.Nielsen.detects_sheared_cube_commutator
LEAN
./scripts/check
git diff --check
```
