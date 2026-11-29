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

The exact arithmetic calibration independently doubles and
decodes each of the 2,046 cyclically reduced color lists
of lengths two through ten. It checks free reduction and
compares the normalized square with the original Artin
matrix after multiplying by the frame. Each original matrix
in this finite prefix is different from the identity.

~~~sh
python3 -B notes/fold-reflection-certificate.py
lake build +Proofs.ReflectionWords +Challenge
ulimit -s unlimited
lake env leanchecker Proofs.ReflectionWords
lake env lean --stdin <<'LEAN'
import Challenge
import Proofs.ReflectionWords

open Burau4 Burau4.ReflectionWords

example (L : List Color) (hL : L.IsChain (· ≠ ·))
    (hcyc : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b)
    (hlen : 2 ≤ L.length) (he : eval L ^ 2 = 1) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 :=
  unfaithful_of_reflection_square L hL hcyc hlen he

#print axioms reflection_square
#print axioms decodedSquare_eval
#print axioms decodedSquare_ne_one
#print axioms unfaithful_of_reflection_square
LEAN
~~~

Each audit reports only `propext`, `Classical.choice`, and
`Quot.sound`. The example checks the conclusion with the
same existential type as `Challenge.unfaithful`, given
an exact reflection square.
