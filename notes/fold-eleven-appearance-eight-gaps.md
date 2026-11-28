# Eleven appearances with eight odd reflection gaps

A cyclically reduced odd reflection word with exactly eleven occurrences
of a chosen color and eight odd gaps around that color has nonidentity
matrix square. No exterior or interior exponent is bounded.

As in the [ten-appearance seven-gap proof](fold-ten-appearance-seven-gaps.md),
cut at the odd gaps and write \(G=K_0S\cdots K_7S\). Each of the eight
arcs contains at least one \(T\), so exactly three interior powers
of \(A\) occur in total. Each is nonzero. A cyclic rotation gives
one of the fifteen count shapes enumerated by the replay. Indeed
there are \(\binom{10}{7}=120\) count tuples, and a nontrivial
rotation fixing a tuple would make its sum a multiple of two,
which is impossible for sum three.

## Integral normalization with two fixed phases

The [even-gap line normalization](fold-four-reflection-gaps.md)
makes all first-line characters one by an integral boundary
conjugation. Write the exterior starts as \(a_i\). In the
normalized frame with \(z=-t\), make a second boundary change.
Set \(C_0=\operatorname{diag}(z^{-a_1},z^{-a_0},1)\) and
\(C_{i+1}=S C_i S\). Then
\[
 C_i K_i S C_{i+1}^{-1}=(C_i K_i C_i^{-1})S .
\]
The eight turns return to \(C_0\), so the product is conjugate.
The plane conjugation subtracts \(a_0\) from every even initial
phase and \(a_1\) from every odd one; it changes the terminal
phase accordingly. The interior exponents are unaffected. Thus
\(a_0=a_1=0\) and all phases are integral. The six free exterior
phases and three interior exponents give the same phase count
as in the seven-gap replay.

## Residues and exact derivatives

The shared field check now runs on the fifteen eight-turn shapes.
In \(\mathbb F_{950000017}\) it verifies the primitive order-seven
value \(z=195558816\) and checks \(7^9\) exponent residues per shape.
The trace-one and square tests leave 99,147 of the 605,304,105
tuples. All zero-residue interiors are included in the scan.

The first derivatives of the trace and \(J\)-self-adjointness
conditions at a primitive seventh root leave 422 tuples. As in the
seven-gap proof, the derivative multipliers are the actual exponents.
In the second derivative, keep all seven coefficient slots of
\(\mathbb Q[z]/(z^7-1)\) and substitute the first derivative's affine
equations. The quadratic row-span check forces an interior exponent
or a product of two interior exponents to vanish in 80 of the
remaining tuples. Since the interior powers were nonzero, all 80
are excluded. This includes the one nonpalindromic profile still
present after first derivatives of the one-four-copy shape.

## Palindromic tails

The other 342 tuples have a first arc with four \(T\)'s and
seven single-\(T\) arcs. Their first systems force the actual
phase equalities \(a_1=a_7,\ a_2=a_6,\ a_3=a_5\). With
\(V=S K_1 S\cdots K_7 S\), these say that \(V\) is a palindrome
of involutions. Hence \(V^2=I\). If \(G=K_0V\) also squares to
identity, \(K_0 V K_0=V\), so \(K_0\) fixes \(V e_1\).

At \(z=1\), the powers of \(A\) specialize to identity and
\(V=S(ST)^{-7}\). Put \(N=(ST)-I\) at this value.
The same calculation as in the seven-gap case gives
\(N^3=0,\ Ne_1=(-1,1,0)^{\mathsf T}\), and
\(N^2e_1=(-2,-2,2)^{\mathsf T}\). This time the binomial
calculation gives \(V e_1=(-63,-48,56)^{\mathsf T}\).
Thus the plane projection is nonzero over the Laurent fraction
field. The anisotropic plane isometry \(K_0\) fixes it and
preserves its orthogonal complement. Its determinant is one,
because it contains four \(T\)'s and has first-line character one.
It follows that \(K_0\) is identity. Its even word has nonzero
interior powers and hence is nontrivial in the plane ping-pong
subgroup. This contradiction eliminates the palindromic profiles.

## Replay and scope

Run from the repository root.

    python3 -B notes/fold-ten-appearance-seven-gaps/check.py --even

The default mode still checks the original seven-gap proof. The
bounded coefficient argument for the shared C++ stages now applies
with at most eleven copies of \(T\) and fits the same signed
64-bit arithmetic. The Python row operations remain exact.
These field and Laurent computations run outside Lean.

With the even gap exclusions through six and the separate
ten-gap case, this excludes eleven occurrences of a chosen color.
