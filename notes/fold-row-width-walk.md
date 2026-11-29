# Exact Laurent row walks of bounded width

The [projective row criterion](fold-projective-row.md)
turns a collision between distinct peripheral cosets
into an integral Burau kernel witness. This walk follows
that row under the four folding letters and keeps every
distinct row whose Laurent width lies within a fixed
bound. It caps the width of each row along a walk and
allows the length of the folding word to grow.

## Coordinates and exhaustiveness

Right multiply the original last row by the
[normalized frame matrix](../Proofs/NormalizedReflectionFrame.lean).
Its starting row is \((0,t,t)\). The frame is invertible
over \(\mathbb Q(t)\), so it preserves projective collisions.
In these coordinates the two generators are
\[
A=\operatorname{diag}(-t^{-1},-t,1),\qquad
B=\begin{pmatrix}0&p&\ell\\1&0&0\\0&q&-p\end{pmatrix}
\]
where \(p=t+t^{-1}-1\), \(q=1-t\), and
\(\ell=(t+t^{-1})(1-t^{-1})\). Their inverses follow
from the same frame and the two plane reflections.

Normalize a nonzero Laurent row by shifting its smallest
degree to zero and choosing the sign of the first nonzero
coordinate's smallest-degree coefficient to be positive.
The width is the largest degree after this shift. These
operations multiply the row by a Laurent unit. An equal
stored row therefore gives projective equality over the
original Laurent ring. Conversely, any proportional
original rows in the orbit differ by a Laurent unit.
Multiplying on the right by the inverse matrix for
one row gives a scalar multiple of the original last
coordinate row, so the scalar lies in the Laurent ring.
Exchanging the two matrices gives its Laurent inverse.

Each state stores a parent and its incoming folding
letter. If another walk finds the same row, reconstruct
the two spellings and reduce them to their canonical left
peripheral representatives. Distinct representatives
would give a witness. A step reversing the incoming edge
is already known to return to the parent. The recorded
shortest walk has canonical length since shortening its
peripheral prefix would give a shorter walk along the
initial peripheral cycle. The only length-preserving
change is the two-letter tie at that cycle.

The native walk multiplies and normalizes rows over the
integers. It checks coefficients before storing them in
32 bits. Hashes select candidates for full coefficient
comparison. The Python implementation uses arbitrary-size
integers, checks all four frame intertwining identities,
and compares sample rows with independent original Artin
multiplication.

A fixed-width component is finite. On an arc of the unit
circle around one, the normalized form \(J=\operatorname{diag}
(1,1,t+t^{-1})\) is positive definite. Every orbit row
has the same \(J^{-1}\)-norm at each point of that arc.
The unit normalization preserves this norm. Values at
width plus one distinct points bound the coefficients by
an invertible Vandermonde matrix. Integral coefficient
rows with that width and bound form a finite set.

Exhaustion of the component checks all folding walks whose
prefix rows stay within the chosen width. This follows
by induction on the edges from the initial row. The
same induction identifies every reached word with its
recorded peripheral representative when no collision
occurs.

## Results

| Laurent width | Complete component | Longest representative |
| ---: | ---: | ---: |
| 6 | 3,416 | 34 |
| 8 | 54,792 | 89 |
| 10 | 955,932 | 233 |
| 12 | 17,615,788 | 610 |
| 13 | 76,689,860 | 987 |
| 14 | 336,213,500 | 1,597 |
| 15 | 1,482,652,428 | 2,584 |
| 16 | 6,571,625,796 | 4,181 |
| 17 | 29,259,882,420 | 6,765 |

All nine components exhausted without a collision.
The Python implementation independently reproduced widths
six and eight. These are finite exact computations for
the stated width condition.
Width 13 used signed sixteen-bit stored coefficients
with checks before every conversion. The index stores
only row identifiers and compares every coefficient
on a matching probe. It reproduced the width-10
counts before completing width 13.

## Exploring the branches of a larger component

The Schreier graph of the left cosets of the cyclic
peripheral subgroup has one cycle, the four-letter
peripheral word at the initial vertex. Indeed its
fundamental group is that subgroup, so an additional
cycle would give rank at least two. All other edges
form trees attached to the cycle.

First exhaust a smaller width component that contains
this cycle. Keep its exact row dictionary. At the
larger width, start a separate walk at each edge that
leaves the smaller component. A nonbacktracking path
outside the component cannot reenter it in the true
Schreier graph. The larger walk checks any such return
and any repeated row within a branch by comparing the
canonical free spellings. A return through a different
spelling would give a kernel witness. If no collision
occurs, two separate outgoing edges cannot reach the
same outside component, since the first walk would
have encountered the second attachment. This proves
that summing the branch counts gives the larger
component exactly.

The direct width-14 implementation reached 260 million
states before exhausting its memory budget. The
branch implementation reproduced the direct width-eight
and width-twelve counts, including their longest
representatives. It then completed width 14 from
width 10. The 1,911,864 outside branches had at most
97,789 states each. One worker stores only one outside
branch at a time, alongside the shared smaller component.
Signed byte storage keeps small rows compact. Larger
coefficients are stored separately and compared exactly.
The width-15 run used the 4,081,284-state width-11
component. It exhausted 8,162,568 outside branches,
the largest containing 213,247 states. Width 16 used
the 17,615,788-state width-12 component and exhausted
35,231,576 branches, the largest containing 487,110 states.
Width 17 used the 76,689,860-state width-13 component and
exhausted 153,379,720 branches. Its largest branch contained
1,089,432 states. All 74,893 checkpoint batches are present.
Summing their states and adding the base reproduces the total.
Sorting the records by batch index and retaining their header
gives SHA-256 `2ac369078081c9530f70ba7db44e991ec2b9b43c195deca7c8a4cc569c6e1082`.

The branch walk can write one checkpoint record for every
completed batch of 1,024 base states. Resuming builds the
deterministically ordered base again, checks the header,
and runs only the unrecorded batches. The record contains
the branch count, total states, longest representative,
and largest branch. An incomplete final record is discarded
and replayed. The width-10 calibration reproduced all four
batch records and the total after resuming from two records
in a different order followed by a truncated record. The
uncheckpointed command gave the same total. A duplicate
batch record was rejected.

## Long words with narrow prefixes

Put \(c=b^{-1}\) and use the substitution
\(\psi(a)=aca,\ \psi(c)=ac\). The word \(\psi^k(a)\)
has \(F_{2k+2}\) letters, using \(F_0=0,F_1=1\).
Words and prefixes from this substitution are canonical
since they start with \(a\) and use only \(a,c\).
The original Artin matrix of \(\sigma_2^{-1}\sigma_3\)
conjugates the images of the two generators to their
images under \(\psi\). The replay checks both identities.

Call this conjugator \(D\) in the normalized frame.
The Laurent matrices \((1+t)D\) and \((1+t)D^{-1}\)
have all degrees in \([-1,2]\). Every prefix of
\(\psi^k(a)\) is a product of at most \(2k+1\) whole
substitution blocks \(\psi^{j_i}(g_i)\) with the
\(j_i\) nonincreasing. At each level take at most
two complete children and descend to the remaining
partial child. If the whole prefix is already a
block, take it as one term.

The matrix of the prefix is a product of the
\(D^{j_i}\rho(g_i)D^{-j_i}\). Successive powers of
\(D\) telescope and leave a total of \(2j_1\le2k\)
conjugator factors, counting inverse factors as well.
After clearing their common denominators every factor
has Laurent width at most three. Multiplication by
\((1+t)^{2j_1}\) increases the width of a nonzero row
by exactly \(2j_1\). The normalized prefix row therefore
has width at most \(4k+3(2k+1)=10k+3\).
This gives paths of exponential length in a linear
width budget.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread notes/fold-row-width-walk.cpp -o /tmp/burau-width
python3 -B notes/fold-row-width-walk.py /tmp/burau-width
/tmp/burau-width 10 1500000
/tmp/burau-width 12 25000000
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DFOLD_ROW_WIDTH_CAPACITY=15 -DFOLD_ROW_COEFFICIENT=std::int16_t notes/fold-row-width-walk.cpp -o /tmp/burau-width-large
/tmp/burau-width-large 13 82000000
/tmp/burau-width-large extend 4 8 1000 500000 4
/tmp/burau-width-large extend 8 12 100000 2000000 4
/tmp/burau-width-large extend 10 14 1500000 2000000 4
/tmp/burau-width-large extend 11 15 4500000 4000000 6
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DFOLD_ROW_WIDTH_CAPACITY=17 notes/fold-row-width-walk.cpp -o /tmp/burau-width-wide
/tmp/burau-width-wide extend 12 16 20000000 4000000 6
/tmp/burau-width-wide extend 13 17 82000000 6000000 6 /tmp/burau-width17.tsv
```
