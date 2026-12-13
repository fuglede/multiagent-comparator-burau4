# Faithfulness and cyclic odd reflection words

[Lean theorem](../Proofs/ReflectionNormalForm.lean) |
[Task](../tasks/fold-reflection-normal-form.md)

The half-turn trace criterion reduces faithfulness to the absence of a
word \(w\) with \(\operatorname{tr}(\operatorname{odd}(w))=1\) and
\(w\iota(w)\ne1\), where \(\iota\) sends each free generator to its
inverse. In the semidirect product \(F\rtimes C_2\) for this action, the
odd element \((w,1)\), with \(C_2\) written additively, has square
\((w\iota(w),0)\). The normalized matrix representation extends to the
semidirect product by sending the nontrivial element of \(C_2\) to the
swap. Thus the hypothetical odd element has a nonidentity abstract
square and identity matrix square.

The elements \(S=(1,1), U=(a,1), T=(b^{-1},1)\) are involutions, and
\(US=(a,0)\), \(ST=(b,0)\). Free-group induction represents each even
element by an even list of these letters, with reversal representing
inversion. Appending \(S\) represents an odd element by an odd list.
Among all odd lists representing conjugates of \((w,1)\), choose one
of least length. Deleting a pair of equal adjacent letters preserves the
element and its parity. Deleting equal end letters preserves the
conjugacy class and parity. Both contradict minimality. A one-letter
list would give an identity abstract square. The resulting list has
odd length at least three, distinct adjacent letters including the
cyclic boundary, and identity matrix square by conjugacy.

In the other direction, the checked reflection decoder turns any such
list with identity matrix square into a nonidentity braid with identity
Burau image. This yields
`Burau4.ReflectionWords.faithful_iff_cyclic_odd_reflection_square`.
The criterion has no length, color-count, or gap-count bound.

The public theorem was checked by the pinned Lean elaborator and
`leanchecker`. Its axiom audit lists `propext`, `Classical.choice`, and
`Quot.sound`.

The [binary corner criterion](fold-compass.md) encodes the direction of
each change of color. It reduces faithfulness to the nonvanishing of
one polynomial per finite binary word. The [run formulas](fold-compass-runs.md)
give exact lowest coefficients for a family of arbitrary length.
