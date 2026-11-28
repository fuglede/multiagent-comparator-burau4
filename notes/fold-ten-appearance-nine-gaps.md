# Ten appearances with nine odd reflection gaps

A cyclically reduced odd reflection word with exactly ten appearances
of a chosen color and nine odd gaps around that color cannot have
Burau image squaring to the identity. No bound on the length of
any gap is imposed.

Use the [integral reflection frame](fold-half-turn-trace.md) with
\(z=-t\), \(A=US=\operatorname{diag}(z^{-1},z,1)\), and \(S\) the
swap of the first two coordinates. The Nielsen color operations
allow the chosen color to be \(T\). Its plane block is
\[
 T_{\rm plane}=\begin{pmatrix}d&b\\c&g\end{pmatrix}
 =
 \begin{pmatrix}
  -z-1-z^{-1}&-z-1-z^{-1}-z^{-2}\\
  1+z&z+1+z^{-1}
 \end{pmatrix}.
\]
The matrix of an odd product has determinant minus one. If its
square is the identity, its trace is one by the half-turn criterion.

## One double arc and integral phases

Cut the cyclic word at the odd gaps, as in the
[five-gap normalization](fold-five-reflection-gaps.md). Since there
is exactly one even gap, rotating makes the first arc contain two
\(T\)'s with nonzero interior \(A\)-exponent \(m\). All eight
other arcs contain a single \(T\). Write \(z^{\ell_i}\) for the
first-line character of arc \(K_i\). The boundary change
\[
 K_iS\longmapsto A^{v_i}K_iS A^{-v_{i+1}}
             = A^{v_i}K_i A^{v_{i+1}}S
\]
conjugates the whole product and sets each first-line character to
one when \(v_i+v_{i+1}=\ell_i\). The linear recurrence on the odd
cycle gives a unique half-integral solution. All \(v_i\) have the
same fractional part since the \(\ell_i\) are integers. The interior
exponents are unchanged, and each arc's exterior exponents sum to
the negative of its total interior exponent. Their initial
exponents \(a_i\) have a common fractional part.

Conjugate all turns by \(\operatorname{diag}(1,1,z^{a_0})\), which
commutes with \(S\). On each plane block this agrees with
conjugation by \(A^{-a_0}\), so the initial phases become
\(a_i-a_0\). The resulting matrices use only integral powers
of \(z\). Rename these phases \(a_i\), so the complete product is
\[
 G = (T A^{m} T A^{-m} S)\prod_{j=1}^{8}
             (A^{a_j} T A^{-a_j}S),\qquad m\in\mathbb Z\setminus\{0\}.
\]
Both changes of basis preserve its trace and square identity.

## Exact field reduction

Specialize \(z\) to \(404345829\) in \(\mathbb F_{950000063}\).
The field replay checks primality and that the root has exact order
eleven. Every exponent is now read modulo eleven. The normalized
first arc has one interior exponent and there are eight exterior
phases, giving \(11^9=2{,}357{,}947{,}691\) profiles. The finite check
precomputes the four-turn products for the left and right halves
of the eight phase choices. It computes the trace of the resulting
full product as the matrix pairing
\(\operatorname{tr}(XY)=\sum_{i,j}X_{ij}Y_{ji}\), and checks the
square of every trace-one survivor.

Exactly \(11^4=14{,}641\) profiles survive both tests. They are the
profiles
\[
 m=0\pmod {11},\qquad
 a_j=a_{9-j}\pmod {11}\quad(1\le j\le4).
\]
There are six trace-one matches with nonzero interior residue, and
all six fail the square test. Trial division and arithmetic in
the field are exact. All matrix products sum at most three
products of residues, and the trace pairing sums nine.
\(9(950000063-1)^2<2^{63}\), so each fits in signed 64-bit arithmetic.

## Cyclotomic first derivative

The residue conditions hold for an actual involution of Laurent
matrices. To pass back to characteristic zero, work at a formal
primitive eleventh root \(\zeta\) in
\(K=\mathbb Q[z]/(1+z+\cdots+z^{10})\).
Evaluate the Euler derivative \(z\,d/dz\) of the original Laurent
matrices at \(\zeta\). The exponent multipliers in this derivative
are the actual integers, rather than their residues.

Set \(D=\operatorname{diag}(-1,1,0)\).
For each mirror pair choose the exponent on its right as the
common exponent in a baseline word, and take \(m=0\) in its first
arc. The resulting baseline \(G_0\) is a palindrome of involutions
over the Laurent ring. Its square is the identity before and
after specialization. By the congruences, \(G(\zeta)=G_0(\zeta)\).
Let \(\Delta\) be the difference of the Euler derivatives of
\(G\) and \(G_0\), evaluated at \(\zeta\).

Only five exponent parameters contribute to \(\Delta\).

- The derivative of the first turn minus the baseline's is
  \(m(TDT-D)S\). The two derivatives of \(T\) cancel by
  the derivative of \(T^2=I\), since \(A^m(\zeta)=I\).
- At the \(j\)-th single arc for \(1\le j\le4\), the
  derivative difference is
  \[
     (a_j-a_{9-j})\,A^{a_j}[D,T]A^{-a_j}S .
  \]
  The \(T\) derivative is the same for the actual and baseline
  phases at \(\zeta\). There is no difference in the four right
  arcs, whose exponents the baseline copied.

The product rule inserts each difference between the corresponding
prefix and suffix of \(G_0(\zeta)\).
If the original square is the identity, subtracting the derivative
of the baseline square gives
\[
       \Delta G_0(\zeta)+G_0(\zeta)\Delta=0 .
\]
This is a system of rational linear equations in
\((a_1-a_8,a_2-a_7,a_3-a_6,a_4-a_5,m)\).
For every mirror residue profile the replay computes the five
columns, expands each of nine entries in the ten-coefficient
cyclotomic basis, and checks rank five over \(\mathbb Q\).
It follows that \(m=0\), contradicting the nonempty even gap.

The rank replay uses the cyclic polynomial ring modulo \(z^{11}-1\)
to store the evaluated derivative coefficients. It subtracts the
coefficient of \(z^{10}\) from each of the first ten coefficients
to project to \(K\). It does not differentiate reduced polynomials.
The maximum row sum of coefficient absolute values of either
\(T\) or a single turn is at most seven. The \((TDT-D)S\) column
factor has row norm at most fifty, and each phase derivative
factor has row norm at most seven. Thus each anticommutator
before projection has row norm at most \(100\cdot 7^{16}\).
Its coefficient operations and projection fit in signed 64-bit
arithmetic. The rational row elimination uses exact scaled row
operations with overflow checks.

## Replay and scope

Run the two exact C++ checks from the repository root.

    bash notes/fold-ten-appearance-nine-gaps/replay.sh

The reduction and derivative argument are paper deductions, with
exact finite arithmetic replays. This excludes the nine-gap stratum
at ten appearances. Ten appearances with seven odd gaps have
three interior powers and remain a separate case.
