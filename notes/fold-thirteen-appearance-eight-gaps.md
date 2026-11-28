# Thirteen appearances with eight odd reflection gaps

A cyclically reduced odd reflection word with thirteen appearances
of a chosen color and eight odd gaps around that color cannot have
Burau image squaring to identity. All gap lengths are unrestricted.

Use the integral frame and character normalization from the
ten-gap proof. There are eight arcs \(K_i\) with five nonzero
interior exponents \(m_0,\ldots,m_4\). The alternating diagonal
conjugation sets \(a_0=a_1=0\). The six remaining integral
exterior phases \(a_2,\ldots,a_7\) and the five interiors give
eleven variables. [Ten-gap proof](fold-thirteen-appearance-ten-gaps.md)

## Exact shape coverage

The eight arc counts have total five. Rotation and inversion
allow reduction to the dihedral count orbits. There are
\(\binom{12}{7}=792\) weak compositions of five. Nontrivial
rotations force repetition in blocks of even size and fix none.
Each of the four vertex reflections has two fixed positions
and three exchanged pairs. For zero, one or two units in the
pair counts, it fixes \(6\), \(3\cdot4\) or \(6\cdot2\) tuples,
respectively. The other four reflections have no fixed positions
and cannot preserve an odd total. Burnside's lemma gives
\((792+4\cdot30)/16=57\) shapes.

## Field and derivative checks

The replay uses the same exact field specialization and
derivative equations as the ten-gap proof. Each shape checks
all \(5^{11}=48{,}828{,}125\) residue tuples. The signed
64-bit bound applies uniformly to the trace sums.
Of \(2{,}783{,}203{,}125\) total field tuples, 1,538,743
have trace one and identity square.

The exact first derivative of the Laurent square is affine
over the rationals. The inverse-paired tail check extends to
eight arcs. The arc \(K_4\) opposite the anchor must be its
own inverse, and the plane projection of the tail on \(e_1\)
at \(z=1\) must be nonzero. The first derivative pass detects
2,105 such profiles and the direct second pass detects 24 more.

There are 7,036 profiles after the first derivative, 141 after
the immediate second-derivative checks, and 63 after iterated
affine extraction from the quadratic row span. For each of the
63 profiles the cubic check uses all derivatives through order
three and polynomial multiples of total degree at most three.
Its row span forces a single interior to vanish in 20 cases,
a product of two known nonzero interiors in 29, and a product
of three in 14. These products are nonzero on every admissible
word. Therefore no profile remains.

## Replay

From the repository root run

    python3 -B notes/fold-thirteen-appearance-twelve-gaps/replay.py --eight

The replay uses Python 3, C++20 and the GMP development libraries.
The default mode checks twelve gaps and the ten-gap flag checks
ten gaps. The normalization, scope, and tail steps are paper
deductions. Field screening and derivative calculations use
exact external arithmetic.
