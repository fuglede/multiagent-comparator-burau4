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

## Two path families at every crossing count

Put \(m=n+1\). Label the \(2m\) circle tokens from the first
common endpoint, with the last endpoint at token \(m\). In
the path case the matching is \(i\mapsto r-i\pmod{2m}\) with
\(r\) odd. The switch across \(\gamma\) is \(i\mapsto-i\), so
the \(j\)-th chord departure is at \(-jr\) and its arrival at
\((j+1)r\). The two bigonal gaps are at \(c=(r+1)/2\) and
\(c+m\), measured immediately before their tokens. Choose the
gap containing the cap as the origin for the chord depths.

After this shift a departure token \(v\) pairs with \(2m-1-v\).
The chord depth is \(a=\min(v,2m-1-v)\). Let \(W(a)\) count
the marked face depths greater than \(a\). The increment
in the pairing degree is \(-W(a)\) for \(v<m\) and \(+W(a)\)
for \(v\ge m\). This follows by crossing that chord away from
the exterior along the dual path. Switching the cap gap
reverses the step sign and replaces \(a\) by \(m-1-a\), with
\(W\) computed in the new depths.

For \(r=1\), the two common endpoints contribute at depths
zero and \(m\). At least one other mark is at depth \(m\) to
fill the other bigon. From gap one, every increment is positive
and the last has magnitude at least two. The first and last
endpoint terms give the actual extreme degrees. From gap
\(m+1\), every increment is negative and the first has
magnitude at least two, with the same conclusion. The Laurent
width is at least three for every positive crossing count.

For \(r=m-1\), write \(m=2l\). The depths of the two endpoints
are \(l-1,l+1\), exchanged when switching the cap gap. One
other mark is at depth \(m\) and the last is at some depth
\(b\in[1,m]\). Thus
\[
 W(a)=1+\mathbf 1_{a<b}+\mathbf 1_{a<l-1}+\mathbf 1_{a<l+1}.
\]
Interior crossing signs alternate, starting positive. From
gap \(l\), put \(s=2q\) for pair number \(q=0,\ldots,l-1\).
The increments in that pair are as follows.

| Range | First step | Second step |
| --- | --- | --- |
| \(s+1<l\) | \(+W(l-s-1)\) | \(-W(l+s+1)\) |
| \(s+1=l\) | \(+W(0)\) | \(+W(2l-1)\) |
| \(s\ge l\) | \(-W(s-l)\) | \(+W(3l-s-2)\) |

At gap \(3l\) negate both steps and complement each depth.
Every early pair strictly increases its endpoint degree and
every late pair strictly decreases it for either cap. In the
early and late comparisons the low depth counts strictly more
endpoint marks than the high depth. The same strict comparison
holds between neighboring pairs as long as both are early or
both are late.

If \(l\) is even, from gap \(l\) the unique highest degree of
the crossing terms occurs at the odd step of the last early
pair. From gap \(3l\) it occurs at the odd step of the first
late pair. Indeed in the first case the early odd peaks
increase and the late odd steps fall below their prior even
steps. In the second case the early odd steps fall below their
prior even steps and the late odd peaks decrease. Both maxima
give a negative highest coefficient after multiplication by
\(1-t\), above both endpoint degrees.

If \(l\ge3\) is odd, from gap \(l\) the middle pair raises the
degree through both steps and its even step is the unique
maximum. Here the minimum is at zero or the last odd step,
since the late odd degrees strictly decrease. The first endpoint
and that odd crossing contribute positively at the minimum.
From gap \(3l\) the middle pair lowers the degree through both
steps. The first late odd move cannot recover the preceding
low-depth loss. The last early even step is therefore the
unique maximum. The minimum is at the first odd step or at
the last endpoint, with a positive contribution in either case.
Both cases have width greater than one. If \(l=1\) the two
steps have the same sign and the width is again greater than
one. Reflection exchanges \(r\) and \(-r\). The mirror braid
reverses the Laurent parameter and preserves the axis equality
criterion, giving the two mirror cases. This excludes
the rotations \(r\equiv\pm1,\pm(m-1)\pmod{2m}\) at every
crossing count where they occur.

For validation, construct a rational representative of each
small diagram with the polygonal annulus method. Move the two
remaining punctures to their places, shrink the standard arc,
and drag its last puncture around the polygonal model from the
shared endpoint. Return the other punctures by the reverse paths.
The exact Artin multiplication checks the graded formula and
the axis criterion on all placements through four crossings.
[Rational Artin models](arc-ribbon-models.md)

The replay checks 200,322 placements through thirty-two
crossings, including the 214 direct Artin comparisons. For the
path cases through twelve crossings it also compares the dual
tree formula with the shifted-token formula. Of the full set,
7,226 have vanishing capped pairing. The full Laurent pairing
of every one differs from a monomial times \(1+t\). The
enumeration and arithmetic are exact. The geometric reductions
above are paper arguments.

~~~sh
# Requires SymPy for the shared Artin model module.
python3 -B notes/arc-axis-ribbons.py 0 32
~~~
