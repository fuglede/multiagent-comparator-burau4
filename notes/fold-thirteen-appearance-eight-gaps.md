# Thirteen appearances with eight odd reflection gaps

A cyclically reduced odd reflection word with thirteen appearances
of a chosen color and eight odd gaps around that color cannot have
Burau image squaring to identity. All gap lengths are unrestricted.

Use the integral frame and character normalization of the
[ten-gap proof](fold-thirteen-appearance-ten-gaps.md). There are
eight arcs (K_i) with five nonzero interior exponents
(m_0,ldots,m_4). The alternating diagonal conjugation fixes
(a_0=a_1=0). The six remaining integral exterior phases
(a_2,ldots,a_7) and the five interiors give eleven variables.

## Exact shape coverage

The eight arc counts have total five. As in the ten-gap proof,
rotation and inversion allow reduction to the dihedral count
orbits. There are (inom{12}{7}=792) weak compositions of five.
Nontrivial rotations force repetition in blocks of even size and
fix none. Each of the four vertex reflections has two fixed
positions and three exchanged pairs. For zero, one or two units
in the unordered pair counts, it fixes (6), (3cdot4) or
(6cdot2) tuples, respectively. The other four reflections
have no fixed positions and cannot preserve an odd total.
Burnside's lemma gives ((792+4cdot30)/16=57) shapes.

## Field and derivative checks

The replay uses the same exact field specialization and
derivative equations as the ten-gap proof. Each shape checks all
(5^{11}=48{,}828{,}125) residues. The sixty-four-bit bound applies
uniformly to the trace sums. There are (2{,}783{,}203{,}125)
field tuples in total, of which 1,538,743 have trace one and
identity square.

The exact first derivative of the Laurent square is affine over
the rationals. The inverse-paired tail check extends unchanged
to eight arcs. The opposite arc (K_4) relative to the anchor
must be its own inverse, and the plane projection of the tail
on (e_1) at (z=1) must be nonzero. The first derivative pass
detects 2,105 such profiles and the direct second pass detects
another 24 by these conditions.

There are 7,036 profiles after the first derivative, 141 after
the immediate second-derivative checks, and 63 after iterated
affine extraction from the quadratic row span. For each of the
63 profiles the cubic check uses all jets through order three
and polynomial multiples of total degree at most three. Its
row span forces a single interior to vanish in 20 cases,
a product of two known nonzero interiors in 29, and a product
of three in 14. These products are nonzero on every admissible
word. Therefore no profile remains.

## Replay

From the repository root run

    python3 -B notes/fold-thirteen-appearance-twelve-gaps/replay.py --eight

It uses Python 3, C++20 and the GMP development libraries. The
default and `--ten` modes are the earlier twelve- and ten-gap
cases. The normalization, scope, and tail steps are paper
deductions. Field screening and derivative calculations are
exact external arithmetic.
