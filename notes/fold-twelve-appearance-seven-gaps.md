# Twelve appearances with seven odd reflection gaps

If a cyclically reduced odd reflection word contains twelve appearances
of a chosen color and seven odd gaps around that color, its Burau image
does not square to identity. The gap lengths are unrestricted.

Use the
[nine-gap normalization and derivative conventions](fold-twelve-appearance-nine-gaps.md).
After a Nielsen color permutation the chosen color is \(T\).
With \(z=-t\), cut the cyclic word into turns \(B_i=K_iS\)
around the odd gaps. There are seven arcs and five nonempty
even gaps. The interior exponents \(m_0,\ldots,m_4\) from those
even gaps are nonzero. The odd boundary normalization followed
by the common diagonal shift gives \(a_0=0\). Every matrix uses
integer Laurent exponents. The free variables are the five
interiors and six exterior phases \(a_1,\ldots,a_6\).

## The field and shape enumerations

A shape is the seven-tuple of interior counts with total five.
Rotation and inversion identify tuples up to the dihedral action.
Inversion reverses and negates the interior powers in each arc,
so it preserves the nonzero requirement and reverses the count
order up to rotation. There are \(\binom{11}{6}=462\) tuples.
No nontrivial rotation fixes one, since seven is prime and the
sum is five. A reflection of the seven positions has one fixed
position and three exchanged pairs. If the fixed position has
count one, three or five, the sum of the three counts on one
side of the reflection is respectively two, one or zero.
These give six, three and one fixed tuples. Burnside's lemma
therefore gives \((462+7\cdot10)/14=38\) shapes, all generated
by the replay's lexicographic canonicalization.

Use \(z=40942994\) in \(\mathbb F_{999999761}\).
The replay checks primality and that the parameter has exact
order five. It splits the turns at an arc boundary and checks
all \(5^{11}=48{,}828{,}125\) tuples per shape, including all
zero-residue interiors. As in the nine-gap proof,
\(G^2=I\) requires both trace one and identity square.
The exact field tests leave 1,013,492 of the 1,855,468,750
tuples across the 38 shapes. The field trace pairing uses
nine products of residues, with \(9(999999761-1)^2<2^{63}\).

## Exact Euler derivatives and tail exclusions

The replay uses the same cyclic coefficient calculation as the
nine-gap proof, here over \(\mathbb Q[z,z^{-1}]/(z^5-1)\).
It applies the Euler derivative to the original Laurent product
before substituting residues. The coefficients \(e\) in the
derivative of \(A^e\) are the actual exponents. If \(G^2=I\),
its derivatives vanish in all five coefficient slots of this
quotient, including the information at \(z=1\).

The first derivative gives a rational affine system in the
eleven actual exponents. It supplies exclusions by inconsistency,
by forcing a nonzero interior to vanish, or by forcing an
exponent to a value incompatible with its required residue.

The inverse-paired tail argument also applies with seven turns.
If the affine equations force the other arcs around a
determinant-one arc \(K_0\) to pair as \(K_{7-i}=K_i^{-1}\),
then \(G=K_0V\) with \(V=S K_1 S\cdots K_6 S\) and \(V^2=I\).
If \(G^2=I\), \(K_0\) fixes \(V e_1\).
At \(z=1\), \(V\) specializes to an odd word on \(S,T\) with
an odd count of \(S\) and an even count of \(T\), since \(K_0\)
contains an even number of \(T\)'s. It is conjugate to \(S\).
Specialized conjugations by \(S\) and \(T\) preserve odd first
and second coordinates of the axis \((1,-1,0)^\mathsf T\).
Thus \(V e_1\) projects nontrivially to the plane.
The determinant-one anisotropic plane isometry of \(K_0\) would
then be identity. The plane ping-pong on \(A,T A^{-1}T\)
excludes this, because the even arc has a nonempty list of
nonzero interior powers. This deduction also applies if the
inverse-pair conditions are obtained from higher derivatives.

After the first derivative and tail test, 4,887 profiles remain.
The second derivative is evaluated after substitution of the
exact affine solutions. Its rational coefficient row span
detects vanishing of a nonzero constant, an interior exponent,
or a product of two interiors. After these tests 83 profiles
remain. An affine form \(L\) vanishes whenever this row span
contains \(m_iL\), because every interior \(m_i\) is nonzero.
The replay extracts these linear equations as a kernel of
the quotient by the row span, substitutes them, and repeats.
It discards another 46 profiles by inconsistency, a forced
zero, a residue mismatch, or the tail test. There are 37
profiles in nine shapes left for the third derivative.

For each of the 37 profiles, take order three as well as lower
derivatives in the same coefficient ring. Use all their coefficient
equations and their monomial multiples of degree at most three.
The replay can again derive linear equations using the nonzero
interiors and their products. After these substitutions it finds
a vanishing polynomial that is a product of at most three
required nonzero interior powers, with repetition allowed.
The empty product is the constant one. The certificate degrees
are zero in four profiles, one in eight, two in sixteen, and
three in nine. Thus none of the profiles can be an involution.

## Replay and scope

From the repository root run

    python3 -B notes/fold-twelve-appearance-nine-gaps/replay.py --seven

This uses a C++20 compiler and GMP development libraries.
The same replay without the seven option checks the original
nine-gap case. Field arithmetic is exact in signed 64-bit
integers, derivative coefficient arithmetic checks overflow,
and rational row operations use GMP integers and Python
fractions. The shape and plane arguments are paper deductions.
The enumeration and rank calculations are external arithmetic
checks. Combining the seven-gap exclusion with the separate
nine- and eleven-gap results and the exclusions through five
odd gaps covers all twelve-appearance cases.
