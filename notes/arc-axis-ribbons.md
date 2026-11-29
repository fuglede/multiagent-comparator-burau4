# Arc axes and sparse chord diagrams

Faithfulness reduces to distinguishing arcs with the same
endpoints by their Burau axis lines. If a kernel braid fixes
all three standard arcs, isotope it to fix their union, a tree
through the four marked points. Its complement contributes
only a boundary twist, and the determinant detects every
nonzero power of that twist. Otherwise some standard arc and
its image are distinct and have the same axis line. Conversely,
two arcs with the same line give the same isometric half-twist matrix. The
quotient of the two half twists is an integral kernel braid,
and the arc determines its half twist. [Bigelow, Theorem 1.4](https://arxiv.org/abs/math/9904100)

Normalize one of the arcs \(\gamma\) to the middle standard arc.
If \(v\) is the integral column for the other arc \(\alpha\), its
pairing with \(\gamma\) is a fixed unit times
\(t v_1-(1+t)v_2+v_3\). The diagonal pairing is a unit times
\(1+t\). If \(v\) lies on the middle axis, its coordinate there
is a Laurent unit because \(v\) is a column of an invertible
Laurent matrix. Conversely, if the pairing is a signed monomial
times \(1+t\), subtract the corresponding unit multiple of the
middle axis. The difference is orthogonal to the axis and has
zero Hermitian norm, since both columns have the same norm.
The Hermitian form is positive definite on an open arc around
\(t=1\), and a Laurent polynomial vanishing on that arc is zero.
Therefore the difference vanishes. It suffices to look for a
pairing of the form \(t^d(1+t)\) after normalizing the first
endpoint contribution to one. The sign is fixed by evaluation
at one.

## Path and tripod matchings

Cut along \(\gamma\) on the capped sphere. There are \(2n+2\)
boundary tokens, comprising the two common endpoints and one
copy of each crossing on each side. The \(n+1\) pieces of
\(\alpha\) are disjoint chords. The dual graph of the cut disk
across these chords is a tree. Its leaves correspond to chords
with consecutive circular endpoints. The leaves are the bigonal
faces of the original ribbon, since no free endpoint lies inside
one of these faces. At zero crossings the one chord gives both
leaves.

In minimal position in the disk every bigon contains at least
one of the two other punctures or the cap. Thus the dual tree
has two or three leaves. A path gives a circular matching by
one fixed-point-free reflection. For a tripod, cut at its
trivalent face. The three arms are nested stacks of chords
on three consecutive intervals. Their lengths and the circular
starting position describe the whole matching. Use the smallest
of the three boundaries as the start to avoid repetitions.
Following the matching from one endpoint of \(\gamma\) to the
other must visit every chord. This keeps exactly the single-arc
diagrams. The search compares the path and tripod enumeration
with the direct Dyck enumeration through twelve crossings.

If the pairing is a monomial times \(1+t\), it vanishes at minus
one. The capped torus lifts then have parallel primitive slopes.
Their arcs are isotopic on the four-marked sphere. For a positive
crossing count, a first bigon removal on that sphere must use
the cap, since the disk diagram was minimal. An innermost choice
is a bigonal face. The search therefore places the cap in a leaf
by itself. If the two remaining punctures are in the same face,
join them by an arc disjoint from both test arcs. Both half twists
then lie in its faithful cabled stabilizer. This also excludes the
same-face case at arbitrary crossing count.
[Capped homology](arc-joining-one-crossing.md)
[Cabled stabilizer](arc-stabilizer.md)

## The exact pairing on the dual tree

For a crossing, orient \(\alpha,\gamma\) from their first common
endpoint. The interior terms are \((1-t)\epsilon_i t^{d_i}\)
as in the joining case. The last endpoint contributes one
monomial with positive sign. Its two tangent directions are both
incoming, so reversing both rays leaves the relative tangent
orientation unchanged. The local loop rounds the first endpoint
counterclockwise and the last clockwise. These place the first
endpoint on the left of its outgoing \(\gamma\) edge and the
last endpoint on the right of its incoming edge. The same last
face may be used at every interior crossing, since the terminal
edges have winding jump zero for those loops.
[Bigraded local index](arc-joining-two-crossings.md)

The loop for the \(i\)-th term goes forward on the prefix of
\(\gamma\) and backward on the prefix of \(\alpha\). The degree
is minus its total winding about the four punctures. In the
dual tree a path from the exterior to a marked face crosses only
\(\alpha\) edges. Crossing an edge of the active prefix from
right to left adds one to the degree. Crossing it in the other
direction subtracts one. Sum these directed contributions from
the four marked faces and then take the prefix sums in the
order along \(\alpha\). The full sum is the last endpoint
degree. This computes the pairing by exact integers.

For validation, construct a rational representative of each
small diagram with the polygonal annulus method. Move the two
remaining punctures to their places, shrink the standard arc,
and drag its last puncture around the polygonal model from the
shared endpoint. Return the other punctures by the reverse paths.
The exact Artin multiplication checks the graded formula and
the axis criterion on all placements through four crossings.
[Rational Artin models](arc-ribbon-models.md)

The replay checks 200,322 placements through thirty-two
crossings, including the 214 direct Artin comparisons. Of these,
7,226 have vanishing capped pairing. The full Laurent pairing
of every one differs from a monomial times \(1+t\). The
enumeration and arithmetic are exact. The geometric reductions
above are paper arguments.

~~~sh
# Requires SymPy for the shared Artin model module.
python3 -B notes/arc-axis-ribbons.py 0 32
~~~
