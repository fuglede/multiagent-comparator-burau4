# Counting reflections in a kernel word

**Lean-verified.** Use the [three involutions](fold-reflection-normal-form.md)
\(S,U,T\), with \(a=US\) and \(b=ST\). The following results in
[TurnCounts](../Proofs/TurnCounts.lean) are in `Burau4.TurnCollection`.

* `fold_count` and `fold_length` give at least fourteen occurrences
  of **each** generator, counting both signs, in a nontrivial folding
  kernel word. Its reduced free length is at least 28.
* `reflection_count` and `reflection_length` require at least fourteen
  of each color in any nonempty reduced reflection identity, hence
  at least 42 letters.
* `faithful_iff_square_counts` restricts the cyclically reduced odd
  reflection **roots** whose matrix squares to identity to at least
  eight of each color, hence odd length at least 25.

These are different length conventions. The last bound is a Lean
proof of the exclusion through seven occurrences previously studied
by [coefficient computations](fold-reflection-color-count.md).
The [finite odd-word sweep](fold-odd-reflection-sweep.md) goes farther
in total length. Here the other two colors may occur arbitrarily often.
Neither faithfulness nor unfaithfulness follows yet.

## Why ten turns require fourteen atoms

Collect \(a\)-powers to the right using \(a^k S=S a^{-k}\).
An atom \(T_i=a^i T a^{-i}\) costs one occurrence of \(T\). A turn
is a nonempty reduced product of atoms followed by \(S\). Its cost
is the number of atoms. The cost of a path is `mass`.
[TurnBound](../Proofs/TurnBound.lean) proves `bounded_path`,
which keeps upper bounds on both turns and cost during normalization.

A nontrivial kernel element gives a reduced identity with an even number
of turns, at least ten by the [earlier result](fold-turn-intervals.md).
At \(t=-1\) a turn with even cost acts on the height by \(n\mapsto -n\).
One with odd cost acts by \(n\mapsto n-1\). There must be a positive
even number of even-cost turns. This already gives cost at least
fourteen if there are at least twelve turns.

At ten turns, if at most two turns have cost greater than one,
they are even and opposite. The translation contributions between
them must cancel. The next calculation excludes this arrangement.
Thus there are at least three extra atoms, and parity rounds the
bound up to fourteen. See `long_decagon` and `mass_ge_fourteen` in
[TurnMass](../Proofs/TurnMass.lean).

## Opposite turns separated by four singletons

Set \(t=-z\), \(s=-z-z^{-1}\), \(P=1-s\), \(J=1-P^2\), and use a
bar for Laurent inversion. For two four-singleton sides read in
opposite directions, denote their first columns by \((x,y,r)\)
and \((x',y',r')\). The [meeting equation](fold-turn-meeting.md)
forces \(y=y'\) and \(x'=Dx+Br\), where \(D,B\) are the first row
of the intervening two-dimensional block. By preservation of
\(\operatorname{diag}(1,1,s)\),

\[
 N=1-y\bar y=x\bar x+s r\bar r,\qquad
 B\bar B=s(1-D\bar D).
\]

Expanding the norm of \(x'-Dx\) and multiplying by \(N\) gives
[the product identity](../Proofs/TurnForm.lean)

\[
 (DN-x'\bar x)(\bar D N-x\bar x')
       =(N-x\bar x)(N-x'\bar x').
\]

For consecutive singleton indices \(a,b,c,d\), put \(u=c-a\),
\(v=d-b\), \(w=a-d\). [TurnSingles](../Proofs/TurnSingles.lean)
computes
\[
 F=z^w(P-z^u-z^v),\qquad y=PJF,\qquad x=P(P+Jz^{-v}).
\]
Thus the same \(F\) occurs on both sides, potentially with different
parameters. Let \(h\) be its support width. It is nonzero as a
polynomial, and \(N\) has top degree \(n=6+h\).

[TurnSpan](../Proofs/TurnSpan.lean) proves
\(\max(0,v)+\max(0,-v')\le h+1\), except possibly when
\(h=0,\ v=1,\ v'=-1\). For instance, if \(v>1\), the negative term
at \(w+v\) survives and one of \(w-1,w\) retains a positive
coefficient. When also \(v'<-1\), that positive coefficient forces
\(w'-1\le w\), and the negative term at \(w'+v'\) survives too.

The bound \(\deg x\le\max(2,3-v)\) puts both factors on the right
at degree at most \(n\). On the left, \(D,\bar D\) have degree
at least two for any nonsingleton reduced block. The mixed term
\(x'\bar x\) has degree at most \(n+1\) outside the exception.
In the exception it has degree \(n+2\) and leading coefficient \(+1\).
If \(D\) has degree two its leading coefficient is \(+1\), while
that of \(N\) is negative. The subtraction still cannot cancel.
The same reasoning applies to the second factor with the sides
interchanged. The left has degree greater than \(2n\), a contradiction.
[TurnDominance](../Proofs/TurnDominance.lean) proves this comparison
and `Sides.no_opposite` applies it even when the opposite block has
unrestricted cost.

When the two exceptional turns have length exactly two, the
[seven-turn reconstruction](fold-compass-seven.md) also excludes
five singletons on either side. Its proof uses the third moment of
a Laurent polynomial to distinguish arbitrary integer indices.

## Why seven occurrences cannot suffice in an odd root

The cyclic permutation \(S\mapsto U\mapsto T\mapsto S\) induces
\(a\mapsto (ab)^{-1}, b\mapsto a\). It preserves the kernel by
[Nielsen invariance](../Proofs/Nielsen.lean). This transfers the
cost bound to all three colors in [TurnOccurrences](../Proofs/TurnOccurrences.lean).
A signed \(a\)-letter expands to \(US\) or \(SU\) and a signed
\(b\)-letter to \(ST\) or \(TS\), giving the folding bound.

For an odd root with seven copies of \(T\), collection leaves an even
number of swaps. The residual axis power then doubles upon squaring,
so [the drift test](../Proofs/TurnDrift.lean) forces it to vanish.
Minimize the swap count under cyclic rotation and cancellation.
Squaring this path gives at least ten swaps and fourteen atoms after
normalization. Therefore the half has at least five swaps, an even
swap count, and exactly seven atoms. Every segment is nontrivial by
minimality, so there are six turns, one double and five singletons.
[TurnSquare](../Proofs/TurnSquare.lean) verifies this argument.

For the five indices \(a,b,c,d,e\), the middle entry of the first
column is
\[
 -P^3+J\left[P^2(Pz^{a-e}-z^{a-c}-z^{c-e})
                         +Jz^{a-e+d-b}\right].
\]
The two sides of the square are read in reverse orders. Their middle
entries coincide. Cancel the common summand and factor \(J\).
Since \(J=1-P^2\), the remaining monomials agree modulo \(P^2\).
The [cube-root jet](fold-three-cover.md) forces the exponents to
agree as integers. After subtracting them and cancelling \(P^2\),
the derivative at \(z=1\) gives equality of the outer differences
\(a-e\) for the two sides. Thus \(a=e,\ b=d\).

The side is now a palindrome. The double turn would have to fix
the resulting two-component vector. Applying the first involution to
both sides shows that the individual atoms have the same action.
Their lower rows give
\((1+z)(z^{-i}-z^{-j})x=0\) with \(x\ne0\), forcing \(i=j\).
This contradicts reduction. See [TurnRoot](../Proofs/TurnRoot.lean)
and [TurnFiveSide](../Proofs/TurnFiveSide.lean).

## Focused checks

```sh
lake build Proofs.TurnCounts
lake env lean --stdin <<'LEAN'
import Proofs.TurnCounts
open Burau4.TurnCollection
#print axioms Sides.incompatible
#print axioms mass_ge_fourteen
#print axioms Sides.no_seven
#print axioms fold_count
#print axioms reflection_length
#print axioms faithful_iff_square_counts
LEAN
lake env leanchecker -v Proofs.TurnSquare
lake env leanchecker -v Proofs.TurnCounts
```

The build and both replays passed. The audit listed only `propext`,
`Classical.choice` and `Quot.sound`.
