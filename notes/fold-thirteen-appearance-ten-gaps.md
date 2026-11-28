# Thirteen appearances with ten odd reflection gaps

A cyclically reduced odd reflection word with thirteen appearances
of a chosen color and ten odd gaps around that color cannot have
Burau image squaring to identity. Every gap length is unrestricted.

Use the normalized reflection frame of the
[twelve-gap case](fold-thirteen-appearance-twelve-gaps.md), with
\(z=-t\), \(A=US=\operatorname{diag}(z^{-1},z,1)\), and \(S\) the
swap of the first two coordinates. A Nielsen color change takes
the chosen color to \(T\). Cutting at the ten odd gaps gives
\(G=(K_0S)\cdots(K_9S)\), with three nonempty even gaps.
Their interior \(A\)-powers \(m_0,m_1,m_2\) are nonzero.
The same character-one normalization and integral alternating
diagonal shift give \(a_0=a_1=0\). The remaining exterior
phases \(a_2,\ldots,a_9\) and the three interiors are unrestricted
integers apart from the nonzero requirement.

## Shape and field coverage

The shape is the ten-tuple of interior counts \(r_i\), with
sum three. Rotation preserves the square condition. Inversion
exchanges the arc order with its reverse up to rotation and
reverses and negates each arc's interior powers. Thus it suffices
to take the maximum over rotations and reversal of each shape.
There are \(\binom{12}{9}=220\) count tuples, and no nontrivial
rotation fixes one because the sum is coprime to ten.
Each of the five reflections through two fixed positions fixes
twelve tuples. Four have all the count on the fixed positions,
and eight put one count on each of an exchanged pair and the
last on a fixed position. The other five reflections fix none
because the total is odd. Burnside's lemma gives fourteen
shapes, which the replay generates independently.

The field specialization is the same order-five parameter
\(z=40942994\) in \(\mathbb F_{999999761}\). The field replay
verifies primality and the parameter's order. For every shape
it partitions the eleven exponent variables at an arc boundary,
enumerates each block independently, and takes their full
Cartesian product. Every actual exponent contributes its
residue, including interior powers with zero residue.
Trace one and identity square are both necessary for an
integral involution, as in the twelve-gap case. The exact
field tests retain 232,010 of the 683,593,750 tuples checked.
The trace dot product has at most nine residue products
and \(9(999999761-1)^2<2^{63}\).

## Exact derivative and tail filters

Use Euler derivatives of the original Laurent matrix product
before evaluation modulo \(z^5-1\). The matrices \(A^e\) in
the quotient use the known residues for their values, whereas
the factor \(e^j\) in their \(j\)-th Euler derivatives uses
the actual exponent. The entire cyclic coefficient ring is
used, so the equations retain all five coefficient slots.
The first derivative of \(G^2\) is affine over the rationals.
It can give inconsistency, force an actual zero interior,
or fix an exponent to a value incompatible with its residue.

The tail check rotates to a determinant-one arc \(K_0\) and
tests whether \(K_{10-i}=K_i^{-1}\) for the arcs of
\(V=S K_1 S\cdots K_9 S\). In each pair the interiors must
be reversed and negated and the opposite start must equal
the initial start plus the sum of the interiors. The central
arc \(K_5\) is paired with itself. These linear conditions
suffice for \(V^2=I\). The replay also requires the \(e_2,e_3\)
component of \(V e_1\) to be nonzero at \(z=1\).
It computes this component by exact integer operations, since
\(K_j\) specializes to \(T^{r_j+1}\) at \(z=1\).

If \(G=K_0 V\) squares to identity, then \(K_0 V K_0=V\).
Applying this equation to \(e_1\) forces \(K_0\) to fix
\(V e_1\). By anisotropy and determinant one its plane block
would be identity, which the faithful plane subgroup
excludes for an arc with nonzero interior powers.
This argument excludes 648 first-derivative profiles and
one following the quadratic check. These are all in
shape \(3000000000\). In that shape
\(V(z=1)=S(ST)^{-9}\) and \(V e_1=(-99,-80,90)^{\mathsf T}\).

Of the 2,461 profiles reaching the second derivative,
56 survive the immediate row-span checks. Extract affine
consequences from the products \(L\) and \(m_iL\) in the
quadratic row span, with \(L\) affine. Since the actual
interiors are nonzero, these imply \(L=0\). Substitution
and repetition leave 22 profiles.

For these profiles compute the full third derivative
of \(G^2\) in the same ring. Take the rational span of its
coefficient rows, those of all previous derivatives, and
all their monomial multiples through total degree three.
As in the twelve-gap case, linear extraction can divide
by products of known nonzero interiors. The final check
encounters a constant-one certificate in four profiles,
an interior in eight, and a product of two interiors in
eight. It derives an affine contradiction in the other two.
Thus every residue profile is excluded.

## Replay and scope

From the repository root run

    python3 -B notes/fold-thirteen-appearance-twelve-gaps/replay.py --ten

The replay needs C++20 and GMP development libraries. The
default mode still checks the twelve-gap case. Derivative
coefficient arithmetic checks overflow, and the row
operations use exact GMP integers and Python fractions.
The normalization and tail arguments are paper deductions
and the finite screens and row calculations are exact external
checks. Eight odd gaps remain separate at thirteen appearances.
