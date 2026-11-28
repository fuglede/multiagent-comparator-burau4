# Certifying a reflection-word kernel witness

The normalized folding matrices act by \(A=\widehat\rho(a)\),
\(B=\widehat\rho(b)\), and the coordinate swap \(S\). The three
reflection letters used by the searches are \(S,AS,SB\).
[ReflectionWords](../Proofs/ReflectionWords.lean) encodes them
as `none`, `some false`, and `some true` respectively, and
checks that each letter matrix is an involution.

The decoder reads the doubled reflection list from left to
right. It discards \(S\), translates \(AS\) to \(a\) and
\(SB\) to \(b^{-1}\), and reverses the sign at every other
reflection position. This implements simultaneous inversion
under conjugation by \(S\). Since the doubled list is even,
the normalized matrix of the decoded free word is exactly
the square of the reflection product.

If adjacent reflection letters differ, the translated list is
freely reduced. Two consecutive translated letters with no
\(S\) between them have different generators. If a single
\(S\) intervenes, the signs come from positions of the same
parity, so equal generators have equal signs. Cyclic reduction
of the reflection list means the last and first letters also
differ, making the doubled list reduced. With at least two
letters, it contains a letter other than \(S\). The decoded
free word is therefore nontrivial. The checked folding
embedding transfers nontriviality to the braid.

A search result can thus supply a cyclically reduced reflection
list and an exact integral matrix identity for its square.
The theorem `unfaithful_of_reflection_square` then gives the
existential statement of the unfaithful Comparator target.
The reduction proof, evaluation identity, and witness theorem
are checked in Lean and use only the permitted axioms.

```sh
lake build Proofs.ReflectionWords
lake env leanchecker Proofs.ReflectionWords
```
