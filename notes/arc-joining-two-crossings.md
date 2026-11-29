# A joining arc crossing one test arc twice

Suppose \(\alpha,\beta\) have four distinct endpoints and
have positive geometric intersection. Let \(\gamma\) join an
endpoint of \(\alpha\) to an endpoint of \(\beta\), with interior
disjoint from \(\beta\). If \(\alpha\) and \(\gamma\) can be put in
minimal position with at most two interior crossings, the integral
Burau pairing of \(\alpha,\beta\) is nonzero. The first two cases
are the [shared-face](arc-cross-face.md) and
[one-crossing](arc-joining-one-crossing.md) arguments.

## The possible pairings with the joining arc

Normalize \(\gamma,\beta\) to the middle and third standard arcs.
Let \(k\) denote the middle covector evaluated on the first arc
column, divided by \(t\). Up to a signed Laurent monomial this is
the specialized bigraded pairing with \(q_1=-1,q_2=t\). The
common endpoint contributes a single monomial. Each interior
crossing contributes \(1-t\) times a signed monomial. Normalize
the common endpoint to one. The sign at an interior crossing is
the orientation of the two outgoing rays of \(\alpha,\gamma\),
with both arcs oriented away from the common endpoint. Indeed
the local connector goes clockwise from the outgoing \(\gamma\)
ray to the adjacent \(\alpha\) ray. The lift of the tangent line
preserves its orientation if that ray is outgoing and reverses it
if it is incoming. The puncture part of the first grading is even.
[Khovanov–Seidel, §3d and Proposition 4.9](https://arxiv.org/pdf/math/0006056)

For a crossing \(i\), follow \(\gamma\) from the shared endpoint
to \(i\) and return on \(\alpha\). Round the shared endpoint
counterclockwise from the \(\alpha\) ray to the \(\gamma\) ray.
The exponent of the crossing term is minus the total winding
of this loop about the four punctures. This is the difference
between the two local reference paths in the cyclic cover.
Compute the windings on the complementary faces by giving the
exterior value zero and adding the oriented edge coefficient
when crossing from right to left. At the shared endpoint use
the left side of the outgoing \(\gamma\) edge, since the rounding
places that puncture on the left. At the other marked endpoints
use their incident faces. At one crossing the formula gives
\(1+(1-t)t^3\) and its reciprocal, as in the direct Artin model.

An oriented ribbon embedding is determined by the order of the
crossings on the two arcs, their oriented signs, and the positions
of the fourth puncture and the exterior face. This follows by
matching regular neighborhoods of the graphs and extending across
the complementary punctured disks. At two crossings there must be
three complementary faces. Every two-edge face must contain the
fourth puncture or be the exterior. An empty bounded bigon would
allow removal of a crossing, or of both if its vertices are both
interior. The replay enumerates 24 placements under these tests.

If the original pairing vanished, the capped slope would force
\(|k(-1)|=1\). This removes 16 placements. Two more give no
Laurent norm factor for \((1+s-N(k))/s\), where \(s=t+t^{-1}\)
and \(N(k)=k(t)k(t^{-1})\). This follows from the unitary norm
equation for the orthogonal first arc column.
[Capped slope](arc-joining-one-crossing.md)
[Norm and transport equations](arc-cabled-transport.md)

## Models for the six remaining embeddings

Fix \(X,Y,Z\) as the Artin generators and \(E=(ZY)^3\). For
the crossings in the same order on the two arcs, the surviving
model is \(X^{-1}E^2(\alpha_0)\) and its mirror. The annular twist
\(X^{-1}EX\) has a boundary meeting each of \(\gamma,\alpha_0\)
once, as in the one-crossing model. Its square introduces at most
two interior crossings. The computed pairing has five distinct
terms and so needs at least two. Its normalized pairing and the
ribbon table identify the specified embedding.

For the reversed order, use the polygonal models in the replay
and their mirrors. The marked points are \((-2,0),(0,0),(8,0),(10,0)\),
with \(\gamma\) from \((0,0)\) to \((8,0)\). The common outer
loop travels from \((6,0)\) to \((2,0)\) along the outside of
the picture, so its two-edge face is exterior and all marked
points lie on its bounded side. The short path places the fourth
puncture in the face of \((8,0)\), as seen along the horizontal
segment between them. The long path places it in the face of
\((-2,0)\). A connector in that face goes through \((10,4)\),
\((-5/2,4)\), and \((-5/2,1/2)\). Both paths have the indicated
two crossings and no self-intersections.

For each polygonal model, slide the first point toward the shared
endpoint along \(\alpha_0\), round it onto the initial ray, and
drag the first point along the model. The other punctures stay
fixed. The image of the initially short arc is the model. Reading
the crossings of the moving point with the three vertical lines
through the stationary points gives the Artin word. The replay
checks the resulting middle covectors against the ribbon formula.

## Transport

With each of the six reference arcs, all possible integral
orthogonal columns lie in one trial axis modulo the last-three
twist. The exact two-adic peeling runs terminate for all these
directions. The two long-path diagrams give no match in either
coset of the cabled stabilizer. The other four diagrams each give
one exact Laurent transport. All four transported commutators
reduce to trivial braids by the free folding calculation. Half
twists on arcs with four distinct endpoints commute precisely
when their arcs can be made disjoint, which contradicts positive
geometric intersection in these cases.

For the long path, the terminal target slope is \(-2/11\) and
the two reference slopes are \(2/5\) and \(6/7\). In the mirror,
the terminal target slope is \(6/5\) and the reference slopes
are \(14/11\) and \(-6\). This combines a paper classification
with exact rational and Laurent computations.

~~~sh
# Requires SymPy for exact polynomial factoring.
python3 -B notes/arc-joining-two-crossings.py
~~~
