# Eleven appearances with ten odd reflection gaps

A cyclically reduced odd reflection word with exactly eleven
appearances of a chosen color and ten odd gaps around that color
cannot have Burau image squaring to the identity. The proof allows
arbitrary lengths for every gap.

Use the [integral reflection frame](fold-half-turn-trace.md) with
\(z=-t\), \(A=US=\operatorname{diag}(z^{-1},z,1)\), and \(S\) the
swap of the first two coordinates. The chosen color can be \(T\)
by the same Nielsen permutations. Assume the matrix squares to
identity. Then it has determinant minus one and trace one.

## The ten-turn normalization

Cut the word at the odd gaps. There is one even gap, so rotate
to place the double arc first. The
[even-gap character normalization](fold-four-reflection-gaps.md)
sets the first-line characters to one with integral boundary
powers. The remaining arc matrices are
\[
 K_0=A^{a_0} T A^m T A^{-m-a_0},\qquad
 K_i=A^{a_i}T A^{-a_i}\quad(1\le i\le9).
\]
The even gap is nonempty, so \(m\ne0\).

An integral normalization sets both \(a_0=a_1=0\).
Define \(C_0=\operatorname{diag}(z^{-a_1},z^{-a_0},1)\) and
\(C_{i+1}=SC_iS\). The ten-turn period gives \(C_{10}=C_0\).
Replacing \(K_iS\) by \(C_i K_iS C_{i+1}^{-1}\) conjugates
the product and changes each turn to
\((C_iK_iC_i^{-1})S\). On the plane these conjugations shift
the initial phase by \(-a_0\) at even indices and by \(-a_1\)
at odd indices. The terminal phase changes by the opposite amount.
Renaming the phases, the complete matrix is
\[
 G=(T A^m T A^{-m}S)(TS)\prod_{j=2}^{9}(A^{a_j}T A^{-a_j}S).
\]

## Field and first-derivative exclusions

Use the shared
[order-eleven field and Euler derivative replays](fold-ten-appearance-nine-gaps.md).
The field specialization is \(z=404345829\) in
\(\mathbb F_{950000063}\). With the two exterior phases fixed,
there are \(11^9=2{,}357{,}947{,}691\) residue profiles for the
interior exponent and the other eight phases.
The four-turn split puts both fixed turns in the left prefix.
Of the trace-one matches, precisely \(11^4=14{,}641\) also square
to the identity. They are exactly
\[
 m=a_9=0,\qquad
 a_2=a_8,\quad a_3=a_7,\quad a_4=a_6\pmod {11}.
\]
The four free residues are \(a_2,a_3,a_4,a_5\).
The two extra trace-one matches fail the square test.

To use these congruences in characteristic zero, evaluate at a
formal primitive eleventh root. Set \(m=0\) in a baseline word.
Choose the four left phase exponents \(a_1,a_2,a_3,a_4\) as
the common exponents of their mirror pairs, keeping \(a_5\) as
the center. This baseline is the palindrome
\[
 S K_1 S K_2 S K_3 S K_4 S K_5 S K_4 S K_3 S K_2 S K_1 S
\]
of involutions over the Laurent ring. Its matrix \(G_0\) agrees
with \(G\) at the root, and its square is identically one.

As in the shared derivative argument, subtract the Euler derivative
of the baseline matrix from that of the actual matrix. Writing
\(D=\operatorname{diag}(-1,1,0)\), the first-turn column factor is
\((TDT-D)S\), multiplied by the actual \(m\). The other four
columns are \(A^{a_i}[D,T]A^{-a_i}S\) at positions \(i=6,7,8,9\),
multiplied by \(a_i-a_{10-i}\), respectively. These are all the
differences of derivatives because the other starters agree with
the baseline. The product rule inserts each column factor between
the corresponding prefix and suffix of \(G_0\).

The square derivative must then satisfy
\(\Delta G_0+G_0\Delta=0\) at the formal root. The rank calculation
is over the rationals, using the ten cyclotomic coefficients of
each matrix entry. All five columns are independent in each of
the 14,641 cases. In particular the actual \(m\) is zero, which
contradicts the nonempty even gap. The coefficient bound from the
shared replay extends to \(100\cdot7^{18}\) since the baseline has
nine single turns. Subtracting the projection coefficient still
fits signed 64-bit arithmetic. The rational row operations use
overflow-checked 128-bit temporaries.

## Replay and scope

Run from the repository root.

    bash notes/fold-ten-appearance-nine-gaps/replay.sh --even

This checks both exact replays for the ten-turn case. The reductions
are paper deductions. The field and rational rank computations
are exact external checks. Eleven appearances with eight odd gaps
have three interior powers and remain a separate case.
