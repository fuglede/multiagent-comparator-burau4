# Seven odd gaps with six single-reflection arcs

Let a cyclically reduced odd word on the three reflections have seven
odd gaps around a chosen color \(T\). Suppose six of the seven arcs
contain one \(T\) each. The remaining arc can contain any positive
number of \(T\)'s and any nonzero intervening powers. The odd total
length forces an even number of \(T\)'s in that remaining arc. This
stratum admits no identity square.

## Normalize the arcs

Work in the integral reflection frame described in the
[three-gap reduction](fold-three-reflection-gaps.md). Write \(z=-t\),
\(A=\operatorname{diag}(z^{-1},z,1)\), \(s=-z-z^{-1}\),
\(p=s-1\), \(q=1+z\), and \(J=\operatorname{diag}(1,1,s)\). Here
\(S\) swaps the first two coordinates and
\[
T=\begin{pmatrix}1&0&0\\0&p&s\bar q\\0&q&-p\end{pmatrix}.
\]
The bar inverts \(z\). Rotate the word so it starts with the arbitrary
arc. Each odd gap in \(S,U\) is an \(A\)-power followed by \(S\),
where \(A=US\). Each nonempty even gap is a nonzero \(A\)-power.
The product therefore has the form
\(G=K_0S K_1S\cdots K_6S\) with each arc in the vertex group
\(\langle A,T\rangle\) and outside \(\langle A\rangle\).

An arc acts on the first coordinate by a power \(z^{\ell_i}\).
Inserting frame changes \(A^{v_i}\) at the boundaries conjugates
\(G\) and changes \(K_i\) to \(A^{v_i}K_iA^{v_{i+1}}\), since
\(SA^v=A^{-v}S\). The equations \(v_i+v_{i+1}=\ell_i\) have a unique
half-integral solution around the odd cycle. All \(v_i\) have the
same fractional part. They make the first character of each arc one.
Thus the six single-reflection arcs are
\(K_i=A^{a_i}TA^{-a_i}\) for \(1\le i\le6\). Conjugating all arcs by
\(\operatorname{diag}(z^c,z^c,1)\) commutes with \(S\) and adds \(c\)
to every initial \(A\)-exponent. Use \(c=-a_1\). All exterior and
interior exponents in the resulting normalized product are integers,
and \(a_1=0\). The frame changes preserve \(J\) in the intermediate
half-power ring, with the bar inverting the half-power.

Put \(V=S(K_1S)\cdots(K_6S)\) so \(G=K_0V\). The first row of
\(G\) equals the first row of \(V\). At \(z=-1\) every simple arc is
\(T(-1)=\operatorname{diag}(1,1,-1)\), and \(V(-1)=S\).

## Reciprocity forces a palindrome or one of eight tuples

The [half-turn criterion](fold-half-turn-trace.md) makes \(I-G\)
rank one and \(JG=\overline G^{\,\mathsf T}J\) for a candidate
involution. Hence \(V_{11}=\bar V_{11}\). In any simple turn \(K_iS\),
the possible transitions with nonzero entries are
\(1\to2\) with entry \(1\), \(2\to1\) with \(p\), \(2\to3\)
with \(s\bar q z^{a_i}\), \(3\to1\) with \(qz^{-a_i}\),
and \(3\to3\) with \(-p\). Set \(\Delta=s\bar q q=1-p^2\).
The six-step paths contributing to \(V_{11}\) start in row two
because of the initial \(S\). Group them by their excursions into
coordinate three. Dividing their sum by the nonzero reciprocal
polynomial \(p\Delta\) gives
\[
\begin{aligned}
F={V_{11}\over p\Delta}={}&p(z^{a_1-a_2}+z^{a_3-a_4}+z^{a_5-a_6})\\
 &+p^2(z^{a_1-a_4}+z^{a_3-a_6})+p^3z^{a_1-a_6}\\
 &+(p^2-1)(z^{a_1-a_3+a_5-a_6}+z^{a_1-a_2+a_4-a_6}).
\end{aligned}
\]
Thus \(F-\bar F=0\) with five unbounded integral variables
\(a_2,\ldots,a_6\).

The exact checker expands this equation into signed integer
coefficients on affine exponents. The first logarithmic derivative
at \(z=1\) supplies an initial affine equation because each summand
\(Cz^e\) contributes \(Ce\) there. At each subsequent step the checker
restricts every exponent to the current rational affine subspace and
combines terms with identical restricted exponents. It clears all
pivot denominators with a common positive scale, which preserves
exponent equality. If a surviving term has coefficient of one sign,
any solution must agree with an exponent of the opposite sign.
The checker branches over such equalities. Each equality with a
possible effect increases the rank. Inconsistent systems and systems
with a row having no integral solution are discarded. With one free
phase, a new equality fixes its value, so the checker tries the exact
integer value directly. This exhausts all integral phase tuples
without bounding their sizes.

The replay visits 5,930 affine states and reaches 114 vanishing leaves.
Every leaf either forces \(a_i=a_{7-i}\) for \(1\le i\le3\) or gives
one signed tuple in the table. The table uses a common sign on all six
entries.

| Phase tuple up to sign | Laurent divisibility that fails |
| --- | --- |
| \((0,0,0,0,1,-1)\) | Columns 2 and 3 |
| \((0,1,1,1,2,-1)\) | Columns 2 and 3 |
| \((0,2,1,1,1,1)\) | Column 3 |
| \((0,3,2,2,2,1)\) | Columns 2 and 3 |

For the divisibility test let \(M=I-G\) and \(D=M_{11}=1-V_{11}\).
Since \(V(-1)=S\), \(D(-1)=1\). Self-adjointness gives
\(M_{21}=\bar M_{12}\), and rank one gives
\(D M_{2j}=M_{21}M_{1j}\) for \(j=2,3\). Therefore
\(D\) must divide \(\bar V_{12}V_{1j}\) in the Laurent ring.
The checker multiplies the six simple turn matrices directly for
each exceptional tuple and verifies a nonzero remainder over
\(\mathbb Q[z,z^{-1}]\) in the columns shown. Ordinary rational
polynomial division after removing each monomial factor suffices,
because the shifted divisor has nonzero constant term.

## Exclude palindromic tails

The phase equalities give \(K_i=K_{7-i}\). Each simple arc is an
involution. With \(P=SK_1SK_2SK_3\), the tail is \(V=PSP^{-1}\),
so \(V^2=I\). If \((K_0V)^2=I\), then \(VK_0V=K_0^{-1}\).
Since \(K_0e_1=e_1\), this implies \(K_0Ve_1=Ve_1\). Its plane
part is nonisotropic over \(\mathbb Q(z)\) because it specializes to
\(e_2\) at \(z=-1\), where \(J=\operatorname{diag}(1,1,2)\).
The determinant-one unitary plane block of \(K_0\) fixes this plane
vector and preserves its one-dimensional orthogonal complement. Its
action on the complement is also identity by the determinant. Thus
\(K_0=I\) as a matrix. This contradicts the vertex-group plane
stabilizer from the [three-gap reduction](fold-three-reflection-gaps.md),
since the arc contains a \(T\) in reduced normal form.

The group and matrix arguments are paper proofs. The affine
classification and the Laurent remainders are exact computations
outside Lean. The proof leaves seven-gap words with two or more
arcs containing multiple \(T\)'s to other arguments.

Run the self-contained replay from the repository root.

```sh
python3 -B notes/fold-seven-gap-one-arbitrary-arc/check.py
```
