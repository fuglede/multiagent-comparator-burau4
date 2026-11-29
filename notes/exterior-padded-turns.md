# Exterior-square bounds with positive padding

Continue in the exterior-square frame, with \(Q=H^2T\),
\(M=H^2T^{-1}\), \(J=HT^{-1}\), and \(K=HT\).
[Exterior-square frame](exterior-turns.md)

Every nonempty product of the following factors has nonidentity
Laurent matrix. Each displayed \(h\) can be any nonnegative integer.
Extra leading powers of \(H\) on any of the factors are allowed.

\[
\begin{gathered}
H,\quad Q,\quad K,\quad (QM)Q,\quad (HM)H^hQ,\\
(M^3)H^hQ^3,\quad (QM^3)H^hQ^2,\quad (HM^3)H^hQ^3,\\
(QM^2)QH^hQ,\quad Q(HM^2)Q^3,\quad Q(JM^2)Q^3,\\
Q^2(JM),\quad QJQ,\quad QJ^2,\quad QJK .
\end{gathered}
\]

The list can also include \(J^{2r}Q^r\) for \(r\ge1\) and
\(QJ^{2r+1}Q^{r+1}\) for \(r\ge0\).

Thus the positive factors can run without a length or power bound
whenever the negative factors can use the displayed neighboring
positive factors. In particular this is an alternative to the
[isolated-turn criterion](exterior-bare-turns.md), using a different
condition on the negative factors. Apply the signed turn transfer
to any cyclic folding word that admits the stated factorization.

## Pair normalization and the positive factors

Normalize the first two coordinates \(X,Y\) so they are polynomial
with a nonzero constant pair \((a,c)\). Allow the third coordinate
\(Z\) to have at most a simple pole. Use \(P=t\bigwedge^2Q\) and
\(F=t\bigwedge^2H\) in the weighted frame. The first two entries
of the third column of \(P\) start at degree two. The first pair
therefore transforms by \((a,c)\mapsto(c,c-a)\) even in the
presence of a simple pole. The third coordinate becomes \(-X\).
This gives drop one and a polynomial third coordinate.

The same \(F\) bound as before holds, since its third column
starts in degrees \(5,4,2\). After a loss of at most one the
third coordinate is polynomial. Also \(L=X+tY\) transforms
into \(-L\) before division. The normalized exterior matrix
\(t^2\bigwedge^2K\) has output
\[
\big(t^2(1-t)(X-Y)+t^4 Z,\ -t(1-t)X-t^2Y,\ X\big).
\]
If \(a\ne0\), its pair loses one and if \(a=0\) the first
coefficient at degree two is \(-c\ne0\). In both cases the
third coordinate has at most a simple pole after division.
Thus \(K\) has nonnegative drop, and its drop from the seed
\((1,0,0)\) is one. The drop from the seed is also positive
for \(H\) and \(Q\).

An additional identity used for first-factor checks concerns
\(H^hQ\) acting on the seed. Its first \(P\) gives pair
\((0,-1)\) and \(L=0\) exactly. Each following \(F\) loses
one, preserves that leading pair, and keeps \(X=-tY\).
Thus \(X\) has valuation exactly one at the end of the run.

## A bound from two-by-two minors

Let \(A\) be a normalized exterior matrix and choose a first-pair
pivot row \(i\) whose first entry \(A_{i0}\) is a unit at zero.
Use two residual rows, with components for columns one and two,
\[
E_j=A_{i0}A_{1-i,j}-A_{1-i,0}A_{ij},\qquad
D_j=A_{i0}A_{2j}-A_{20}A_{ij}\qquad(j=1,2).
\]
For the output column \(u\), these give
\(A_{i0}u_{1-i}-A_{1-i,0}u_i=E_1Y+E_2Z\) and
\(A_{i0}u_2-A_{20}u_i=D_1Y+D_2Z\).
If the first expression on the right has valuation \(r\), the
first pair loses at most \(r\). A lower bound \(r\) or \(r-1\)
on the valuation of the second expression makes the normalized
third coordinate polynomial or at worst a simple pole, respectively.

For the matrices in the next table the nonfirst columns start
strictly above zero, even with an allowed input pole. Thus a
nonzero first input constant already gives loss zero. The table
gives the bound when \(a=0\) and \(c\ne0\). The scale is the
exterior normalization exponent and the pole column is the
maximum order of the output pole after pair normalization.

| Matrix before normalization | Scale | Requirement when \(a=0\) | Pair loss bound | Pole |
| --- | ---: | --- | ---: | ---: |
| \(QM\) | 3 | \(Z\) polynomial | 3 | 0 |
| \(HM\) | 3 | \(Z\) polynomial | 4 | 0 |
| \(M^3\) | 6 | simple pole allowed | 9 | 1 |
| \(QM^3\) | 7 | simple pole allowed | 9 | 1 |
| \(HM^3\) | 7 | simple pole allowed | 10 | 0 |
| \(QM^2\) | 5 | \(Z\) polynomial with constant \(c\) | 7 | 0 |
| \(HM^2\) | 5 | \(Z\) polynomial with constant \(c\) | 8 | 1 |
| \(JM^2\) | 5 | \(Z\) polynomial | 8 | 1 |
| \(Q^2 JM\) | 5 | simple pole allowed | 5 | 0 |
| \(QJ\) | 2 | \(Z\) polynomial with constant \(c\) | 3 | 0 |
| \(QJ^2\) | 3 | simple pole allowed | 3 | 0 |

For most rows the \(Y\) term leads in \(E_1Y+E_2Z\), even
with the indicated input pole. For \(QM^2\), the degree-seven
coefficient is \(c+[t^0]Z=2c\). For \(HM^2\) and \(QJ\) the
\(Z\) term leads. The exact valuations of the four minors
reproduce the bounds on both the first pair and the output pole.
The stated constant condition at \(a=0\) holds just after any
\(P\) step. Indeed the old second constant was then zero,
and the new second and third constants both equal the negative
of the old first constant.

The exterior matrix of \(QJK\) can be normalized at scale
two. Its first pair at zero is \((0,a-c)\). If this vanishes,
then \(a=c\ne0\). Use pivot row one. In each residual row the
\(Y\) coefficient has valuation one and the \(Z\) coefficient
has valuation at least three. The loss is at most one and
the output third coordinate is polynomial. So this factor
always has strict drop.

## Combining the bounds

Each right-hand \(Q\) used for padding pays one unit of possible
negative drop. A right-hand \(Q\) also provides the clean third
coordinate when required. For \(Q(HM^2)Q^3\) and \(Q(JM^2)Q^3\)
the left-hand \(Q\) removes the possible simple pole and
contributes one additional strict drop. The matrix bound for
\(Q^2 JM\) or \(QJ^2\) is already nonnegative. These two factors
have a nonzero first input constant when acting on the seed,
giving positive drop there.

The other padded factors with a possible equality have strict
drop from the seed. After \(Q^3\) its first constant is \(-1\),
and after \(Q^2\) its first constant is also \(-1\). Extra
powers of \(H\) after either of these preserve a nonzero first
constant. In \((QM^2)QH^hQ\), the right-hand \(H^hQ\) gives
pair \((0,-1)\), and the next \(Q\) gives a nonzero first
constant. For \((HM)H^hQ\) the first input valuation to
the reset is one by the exact seed calculation. For \(QJQ\)
the initial \(Q\) again has first coordinate of valuation one,
and the normalized \(QJ\) matrix has a unit pivot and its
other columns start strictly above degree one. Thus the
last normalized block loses exactly one on that input.

For the longer negative-unit factors, let \(A=t\bigwedge^2J\).
Its first column is \((-1,0,0)^{\mathsf T}\), and its lower
two-by-two block squares to \(t^3 I\). The two remaining entries
of the first row start in degrees three and four or higher for
every power \(A^m\), by multiplying the upper block-triangular
matrices. The lower block of \(A^{2r}\) is \(t^{3r}I\), so it
loses at most \(3r\) on a nonzero leading pair and retains a
third pole of order at most one. The right-hand \(Q^r\) supplies
the \(r\) units of possible negative drop. From the seed, \(Q^r\)
leaves first valuation at most one by the first-jet formula.
The first row of \(A^{2r}\) then retains that leading term,
giving strict total drop.

For the odd powers consider \(P A^{2r+1}\). Its first column
equals that of \(PA\). Eliminating this column from the other
two rows discards the top-right terms of \(A^{2r+1}\). The four
remaining residual coefficients are those for \(PA\) multiplied
by \(t^{3r}\), since the lower block of \(A^{2r+1}\) is the lower
block of \(A\) times \(t^{3r}\). The right-hand \(Q^{r+1}\)
ensures the required third constant when \(a=0\). Hence the
loss is at most \(3r+3\) at normalization scale \(2r+2\), and
the third coordinate is polynomial after division. The padding
pays for that loss. On the seed the first coordinate after the
right-hand powers has valuation at most one. In the pivot row
of \(PA^{2r+1}\) the other columns start in degree at least two,
so the block loses at most one there. This gives a strict total
drop for the odd factor as well.

The first factor acting on the seed always has positive drop.
Subsequent factors have nonnegative drop and preserve the
allowed state. Any additional left \(H\) factors are safe by
the \(F\) bound. The product therefore has nonidentity
exterior action, which proves the stated Laurent nonidentity.
The argument is a paper proof with exact coefficient checks.

~~~sh
python3 -B notes/exterior-padded-turns.py
~~~
