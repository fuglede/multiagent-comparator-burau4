# Exact Artin representatives of joining ribbons

Cut the capped disk along the joining arc \(\gamma\). Its two
boundary copies carry one token for each of the \(n\) crossings.
There is one more token at the common endpoint. An embedded
\(\alpha\) cuts into \(n\) disjoint chords on these tokens and a
tail from the unmatched token to the other endpoint of \(\alpha\).
Starting at the common endpoint, follow the chords and switch
copies at each crossing. A valid diagram has one path passing
through every crossing. This recovers the crossing order and
orientation directly from a noncrossing matching.

A chord with consecutive endpoints in the original circular
order bounds a two-edge face. Such a face needs the uncapped
fourth puncture or the exterior. There are at most two of them.
When writing the matching as a Dyck word, two removed tokens can
produce at most two more adjacent matched pairs. Those are the
unmatched tail token and the free endpoint of \(\gamma\). Hence
at most four peaks are needed in the Dyck enumeration. Positive
opening and closing run lengths with nonnegative partial sums
generate exactly these words. The replay compares the resulting
ribbons and pairings against the signed-permutation enumeration
through six crossings. [Two-crossing classification](arc-joining-two-crossings.md)

## Rational models

Place the circle tokens at rational points on a strictly convex
polygon. Insert a vertex between successive tokens to give each
bigon positive area. Represent each matched pair by a straight
chord. A small transverse displacement from a chord gives a
rational point in either adjacent face. Place the cap point and
the fourth puncture in their specified faces. Take a small
homothetic copy of the polygon around the cap point, disjoint
from the chords, tail, and marked points.

Map this polygonal annulus to the annulus between two homothetic
rectangles. Send the original polygon boundary to the inner
rectangle in reversed boundary order. Send the small polygon
around the cap to the outer rectangle. The annulus is partitioned
into quadrilaterals between successive boundary rays. Triangulate
each and map affinely. Both boundary reversals preserve the
surface orientation. Barycentric coordinates split all chord
segments into exactly mapped rational segments. Inside the inner
rectangle, join corresponding tokens across a horizontal model
of \(\gamma\).

Move the fourth puncture from its standard position to the
modeled position along a path outside the original adjacent
arcs. Shrink the first arc to the initial part of the model
and drag its marked endpoint along the full polygonal arc.
Return the first and fourth punctures along paths avoiding
\(\gamma\). The resulting pure braid carries the first standard
arc to a representative of the chosen ribbon. Read its Artin
word by ordering the punctures along a rationally sheared
horizontal projection. The shear avoids the finite set of equal
projected coordinates at polygon vertices. All crossing signs
are computed with exact rational arithmetic.

## Replay results

The replay constructs every reference through three crossings
and compares its exact Artin covector with the graded ribbon
polynomial. At greater lengths it constructs each reference
that survives the capped slope and the two Laurent equations
for an orthogonal column. If the normalized covectors agree,
the exact cabled transport test applies to the trial axes.
[Cabled transport](arc-cabled-transport.md)

| Joining crossings | Ribbon placements | Capped slope exclusions | Norm or residue exclusions | Trial axes | Exact transports |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 6 | 4 | 0 | 2 | 2 |
| 2 | 24 | 16 | 2 | 6 | 4 |
| 3 | 62 | 46 | 4 | 14 | 6 |
| 4 | 118 | 86 | 18 | 14 | 6 |
| 5 | 230 | 180 | 24 | 30 | 10 |
| 6 | 380 | 296 | 58 | 30 | 12 |
| 7 | 520 | 420 | 86 | 14 | 8 |
| 8 | 836 | 666 | 128 | 42 | 16 |
| 9 | 1,166 | 960 | 160 | 46 | 18 |
| 10 | 1,444 | 1,194 | 172 | 78 | 12 |
| 11 | 2,058 | 1,720 | 280 | 66 | 22 |
| 12 | 2,596 | 2,150 | 384 | 74 | 20 |
| 13 | 3,098 | 2,610 | 430 | 58 | 18 |
| 14 | 4,116 | 3,496 | 516 | 108 | 28 |
| 15 | 5,046 | 4,320 | 636 | 94 | 30 |
| 16 | 5,620 | 4,784 | 778 | 62 | 20 |

Every exact transport through sixteen crossings yields a trivial
commutator. The two-adic orbit test resolves every trial in this
range. The topology is a paper argument and the matrices and
orbit comparisons are exact computations.

~~~sh
# Requires SymPy for the norm factorization.
python3 -B notes/arc-ribbon-models.py 1 16
~~~
