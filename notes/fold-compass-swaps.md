# Counting disjoint changes of direction

These are Lean results in `Burau4.Compass`, imported by
[CompassRunStrata](../Proofs/CompassRunStrata.lean). Use the
[binary steps](fold-compass.md) \(P,Q\). An odd square means a
closed word \(w\) of odd length satisfying \(B_w^2=X^{2h(w)}I\).

* An odd square needs **at least eight of each letter** and **at
  least ten cyclic changes**. Thus it has at least five runs of each
  direction. This excludes the entire seven-letter minority case
  from the [moment argument](fold-compass-symmetry.md).
* A zero of \((B_w)_{00}\), with no closure condition, needs
  **at least three of each letter** and **at least four internal
  changes**, hence at least five runs.

Both statements allow arbitrary run lengths. A more local version
bounds the composition of every arc.

## From odd gaps to pairs

Read a cyclic reflection word \(L\) with pivot \(T\). Record one
bit counting non-\(T\) letters since the last \(T\) modulo two.
The other letters are \(S,U\) with \(U=aS\) and \(SaS=a^{-1}\).
Thus a gap of even length can be collected into the axis subgroup
and a gap of odd length uses one additional \(S\). To take care of
a gap crossing the cut, run the bit update once and use its final
value as the initial bit. A visit to \(T\) resets it, so it ends
in the same state.

[`collect_gaps` and `five_swaps`](../Proofs/CompassGapsParity.lean)
implement this by conjugating by \(S\) when the initial bit is set.
For an odd square, \(L L\) is reduced and nonempty. It gives a
nonidentity element with trivial image. The
[ten-swap bound](../Proofs/TurnBound.lean) on this doubled element
forces at least five odd gaps in \(L\).

For a starting color \(i\), let \(t_i\) count the Q steps touching
\(T\) and \(e_i\) count even gaps entered and exited by Q. In an
odd gap exactly one of the two incident steps is Q. In an even
gap both directions agree. Thus
\[
 t_i = \#\text{odd gaps} + 2e_i \ge 5+2e_i .
\]
[`Square.touches_eq`](../Proofs/CompassIncidence.lean) proves this
by a one-step identity with an endpoint correction. Summing over
the three choices of \(i\) counts each Q twice. If \(q=\#Q\),
\[
                       q\ge 8+\sum_i e_i .
\]

Run the three bits in parallel, permuting them after each step so
they are indexed by the current color. Only the bits at \(S,U\)
are needed to count pairs. Write them as \(y,z\). Their update is

| Step | New \((y,z)\) | Count a pair if |
|---|---|---|
| P | \((1-z,0)\) | \(z=1\) |
| Q | \((0,1-y)\) | \(y=1\) |

The two bits record an available preceding P or Q. Taking a pair
clears both bits, so pairs are disjoint. In the cyclic state
[`Square.matching_eq`](../Proofs/CompassMatching.lean) gives exactly
\(q-\sum_i e_i\) pairs. In particular there are at least eight.
The [plane obstruction](fold-compass-runs.md) also forces a cyclic
\(QPQ\). At most one of its two changes can be taken.
[`Square.ten_changes`](../Proofs/CompassSwitches.lean) now follows
from evenness of the cyclic change count.

## Arc bounds

Let \(m(a)=\min(\#P(a),\#Q(a))\). In any partition of the cycle
into arcs \(a_j\),
\[
                         \sum_j(1+m(a_j))\ge8 .
\]
A pair ending on an arc can use at most one letter from outside
that arc. This gives the bound even when the minority direction
differs between arcs. For any contiguous arc \(a\),
\[
                 \#Q(a)-\#P(a) \le q-6 .
\]
Apply [`Square.cut`](../Proofs/CompassPartitions.lean) with the
opposite choice of minority on the complement. In particular no
run of Q has length greater than \(q-6\).

For an open corner zero use the closed square \(w\,\mathrm{back}(w)PPP\).
Use the same partition on the path and its retracing. The triangle
can end at most one pair. This proves
[`corner_partition`](../Proofs/CompassOpenArcs.lean) with lower
bound four instead of eight. Each internal change in \(w\) occurs
twice in the loop. The reversal and the triangle contribute two
additional changes in total, giving
[`corner_four_changes`](../Proofs/CompassOpenTurns.lean).

## The case \(q=8\)

Every loss vanishes and every Q is paired. No arc may contain
three more Q's than P's, so the required Q run of length two
modulo three has length exactly two. Each skipped-translation
count in the [moment calculation](fold-compass-symmetry.md) equals
\(q-t_i\) for one starting color and hence is at most three.
The three counts sum to eight. They are \(2,3,3\) in some order,
so the spread equals two. Consequently
[`Square.eight_length`](../Proofs/CompassEightCase.lean) gives
\[
                    |w|+6\,\mathrm{badPairs}(w)=55 .
\]
This is a necessary condition. Existence at eight remains open.
The [simultaneous run argument](fold-compass-pumping.md) gives
another finite reduction indexed by the number of runs.
