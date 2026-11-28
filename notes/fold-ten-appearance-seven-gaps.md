# Ten appearances with seven odd reflection gaps

A cyclically reduced odd reflection word with ten occurrences of a
chosen color and seven odd gaps around that color cannot have matrix
square equal to the identity. The lengths of all gaps are unrestricted.

Use the [integral reflection frame](fold-half-turn-trace.md) with
\(z=-t\), \(A=US=\operatorname{diag}(z^{-1},z,1)\), and \(S\) the
swap of the first two coordinates. The Nielsen color changes allow
the chosen color to be \(T\). The plane block of \(T\) is
\[
 \begin{pmatrix}
 -z-1-z^{-1}&-z-1-z^{-1}-z^{-2}\\
 1+z&z+1+z^{-1}
 \end{pmatrix}.
\]
The Hermitian form is \(J=\operatorname{diag}(1,1,s)\) with
\(s=-z-z^{-1}\). By the half-turn criterion, a candidate involution
has trace one and is \(J\)-self-adjoint.

## Shapes and integral phase normalization

Cut at the odd gaps to obtain \(G=K_0S\cdots K_6S\) as in the
[five-gap argument](fold-five-reflection-gaps.md).
An arc contains at least one \(T\), and each interior gap is a
nonempty even gap, hence is a nonzero power of \(A\). There are
three interior powers in total. Record their counts in the seven
arcs as a tuple of nonnegative integers with sum three. Cyclic
rotation gives twelve shapes. The replay enumerates every count
tuple before taking its largest cyclic rotation.

Conjugating at the boundaries by \(A^{v_i}\) sets each first-line
character to one when \(v_i+v_{i+1}=\ell_i\), with \(z^{\ell_i}\)
the old character. This odd cyclic system has a half-integral
solution whose entries have the same fractional part. Each initial
phase \(a_i\) thus has the same fractional part. Conjugation by
the common \(\operatorname{diag}(1,1,z^{a_0})\) subtracts \(a_0\)
from all phases and commutes with \(S\). As in the five-gap
normalization the result is integral Laurent, with \(a_0=0\).
The other six exterior phases are arbitrary integers.
If arc \(i\) has ordered interior powers \(m_{i,1},\ldots,m_{i,r_i}\),
its matrix is
\[
 K_i=A^{a_i}T A^{m_{i,1}}T\cdots A^{m_{i,r_i}}T
       A^{-a_i-\sum_j m_{i,j}} .
\]
For \(r_i=0\) this is \(A^{a_i}T A^{-a_i}\). The three \(m\)'s
in arc order are denoted \(m_1,m_2,m_3\); all must be nonzero.

## Complete residue and derivative tests

The field screen specializes \(z\) to \(195558816\) in
\(\mathbb F_{950000017}\), verifies the prime and exact order seven,
and checks every residue of the three interiors and six free
exterior phases. There are \(7^9=40{,}353{,}607\) tuples per shape.
It retains precisely the tuples for which both the specialized
trace is one and the square is the identity. The complete scan
finds 71,208 retained tuples, including those for which all
interior residues vanish.

For a fixed residue tuple let
\[
 F(z)=(\operatorname{tr}(G)-1,\; JG-\overline G^{\mathsf{T}}J).
\]
All entries of \(F\) and every Euler derivative \(D^kF\), where
\(D=z\,d/dz\), vanish for an actual involution. A Laurent term
\(Cz^e\) contributes \(Ce^k z^e\), with \(e\) an integral affine
form in the nine actual exponents. Thus its root-of-unity
evaluation depends on residues only in the power \(z^e\).
The factor \(e^k\) uses the actual integers.

The first replay forms \(DF\) by the matrix product rule in
the cyclic ring modulo \(z^7-1\), storing a linear coefficient
for each of the nine actual powers and one constant coefficient.
For example \(D(A^a)=a\,\operatorname{diag}(-1,1,0)A^a\).
In the adjoint derivative the sign from \(D\bar f=-\overline{Df}\)
changes the subtraction to addition, with the derivative of \(J\)
included separately. Projecting to the primitive-root component
amounts to subtracting the coefficient of \(z^6\) from each of the
other six coefficients. Exact rational row operations on these
linear equations eliminate any inconsistent tuple and any tuple
forcing an actual \(m_i\) to vanish. Congruence incompatibility,
when present, also eliminates the tuple.

The second replay substitutes the affine solutions of the first
systems in the \(Ce^2\) factors. It checks the coefficient equations
in the **full** cyclic ring modulo \(z^7-1\), hence all seven
coefficient slots must vanish. The classes of \(1,z,\ldots,z^6\)
are independent in this ring. Substitution into \(e^2\) uses
rational coefficients and a common denominator squared can be
cleared. An exact rational row-span check finds a polynomial
\(m_i\) or \(m_i m_j\) in each of the 70 second-derivative systems.
These equations contradict the requirement that every interior
exponent is nonzero.

The distinction between the full cyclic ring and its primitive-root
component matters. For example, the all-zero residue tuple of
shape \(1010100\) reduces to actual interiors
\((-k,l,k)\) and exterior phases \((u,v,u,-k,v+k,v+k+l)\).
The full cyclic second derivative forces \(kl=0\). Its coefficient
slots need not remain independent after projection to the
primitive-root component.

## The remaining palindromic tails

The other 349 tuples left by the first tests all have shape
\(3000000\). Every linear system forces the three exact equalities
\(a_1=a_6,\ a_2=a_5,\ a_3=a_4\). These are equalities of actual
phases. Put \(G=K_0V\) with
\(V=S K_1S\cdots K_6S\). The phase equalities make \(V\) a
palindrome of involutions, so \(V^2=I\). From \(G^2=I\) one gets
\(K_0 V K_0=V\), and \(K_0 e_1=e_1\) then gives
\(K_0 V e_1=V e_1\).

At \(z=1\), all powers of \(A\) are identity. Here
\(V=S B^{-6}\) with \(B=ST\) evaluated at \(z=1\).
For \(N=B-I\), direct multiplication gives
\[
 N^3=0,\quad Ne_1=(-1,1,0)^{\mathsf T},\quad
 N^2e_1=(-2,-2,2)^{\mathsf T}.
\]
Thus \(V e_1\) specializes to \((-48,-35,42)^{\mathsf T}\).
Its plane component cannot vanish over the Laurent fraction
field. The plane of \(K_0\) is anisotropic, as in the
[half-turn proof](fold-half-turn-trace.md), after clearing a Laurent
denominator. The plane isometry fixes that nonzero plane vector and
preserves its orthogonal complement. Its determinant is one, since
the arc contains four \(T\)'s and has first-line character one.
It is therefore also identity on the orthogonal line, hence on the
plane. But the abstract arc lies in the even subgroup of
\(\langle A,T\rangle\) and is nontrivial by the nonzero internal
powers. The [plane ping-pong argument](fold-three-reflection-gaps.md)
excludes its identity matrix.

## Verification

The field and Laurent replays use exact arithmetic outside Lean.
The two C++ stages use signed 64-bit integers. Field matrix entries
sum at most three products of residues. For the first jets the
largest matrix row norm obtained by summing Laurent coefficient
magnitudes is at most \(7^{10}\) before differentiation. Each
stored derivative coefficient receives at most ten differentiated
factor contributions with the same product norm. Multiplying by
\(J\) and subtracting adjoints uses bounded additional factors.
These bounds fit in signed 64-bit arithmetic. The Python row
operations use exact unbounded integers and rationals.

Run the complete check from the repository root.

    python3 -B notes/fold-ten-appearance-seven-gaps/check.py

Together with the one-, three-, and five-gap exclusions and the
separate nine-gap case, this removes all words with ten occurrences
of a chosen color.
