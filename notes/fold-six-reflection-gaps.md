# Excluding six odd gaps by exact Laurent support

[Task](../tasks/fold-six-reflection-gaps.md)

Take a cyclically reduced odd word on the three reflections \(S,U,T\).
Cut at the six odd gaps for \(T\), allowing any number of nonempty
even gaps between them. As in the [four-gap argument](fold-four-reflection-gaps.md),
write the resulting cyclic product \(K_0S\cdots K_5S\). Each arc \(K_i\)
has at least one \(T\), and between successive \(T\)'s there is a nonzero
power of \(A=US\). The proof below places no bound on these powers or on
the number of \(T\)'s. Global color permutations preserve the kernel
test by the checked Nielsen identities used in the four-gap argument.

If the matrix squares to identity, it is \(J\)-self-adjoint and
\(I-G\) has rank one. The even-gap normalization gives integer
changes of basis between the arcs with first-line character \(1\)
on each \(K_i\). The recurrence for the changes of basis has a free
initial value. Choose it so the initial \(A\)-power of \(K_0\) is zero.
In the resulting arc, let \(a_i\) be the initial \(A\)-exponent. The
total signed \(A\)-exponent is zero. Set \(z=-t\), write \(A\) as
\(\operatorname{diag}(z^{-1},z,1)\), and retain \(J=\operatorname{diag}(1,1,s)\).

## Two outer coefficients of an arc

Let \(n_i^+\) and \(n_i^-\) count the positive and negative interior
powers of \(A\), and \(u_i^+\) and \(u_i^-\) count those with magnitude
at least two. Put \(r_i=1+n_i^++n_i^-\), the number of \(T\)'s.
Write \(H_i=r_i+\sum_{m<0}|m|\) and \(L_i=r_i+\sum_{m>0}|m|\)
for sums over interior powers. In particular
\[
 0\le u_i^\pm\le n_i^\pm,\qquad
 H_i\ge r_i+n_i^-+u_i^-,\qquad L_i\ge r_i+n_i^++u_i^+.
\]
The corresponding inequality is an equality if the associated
\(u_i^\pm=0\). Since the product of six swaps has even parity,
\(\sum r_i\) is odd. Thus an odd number of the twelve counts
\(n_i^\pm\) are odd, equivalently an odd number are even.

In the \(z\) coordinate, the plane block of \(T\) is
\[
 \begin{pmatrix}
  -z-1-z^{-1}&-z-1-z^{-1}-z^{-2}\\
  z+1&z+1+z^{-1}
 \end{pmatrix}.
\]
The four upper degrees are \(1\), and the lower degrees are
\(-1+\mathrm{row}-\mathrm{column}\) in plane coordinates.
The signs of both extremal coefficients are negative on the first
plane row and positive on the second. Each next coefficient equals
its corresponding extremal coefficient.

For each plane entry of a normalized \(K_i\), the leading path
selects one state at each interior power \(A^m\). At the upper end
it uses the first plane state if \(m>0\) and the second if \(m<0\).
At the lower end the choices are reversed because the row and
column offsets telescope. Each leading path is unique. The relative
next coefficient receives \(r_i\) from the \(r_i\) choices of one
next coefficient of \(T\). It also receives \(-1\) from each path
that flips a single state at \(|m|=1\), since the edge degree loses
one and exactly one row sign changes. All other changes lose at least
two degrees. Consequently the next coefficient is the leading sign
times \(\kappa_i=1+u_i^++u_i^-\), at either end.

Write \(d,b,c,g\) for the two-by-two entries of \(K_i\) in row order.
The degree tables below follow by adding the leading path exponents
and the exterior powers. The terminal exterior exponent is
\(H_i-L_i-a_i\), since the signed sum of all powers is zero.
A lower outward degree is the negative of the lowest exponent.

| Plane entry | Highest degree | Lower outward degree |
| --- | --- | --- |
| \(d\) | \(H_i\) | \(L_i\) |
| \(b\) | \(L_i+a_i\) | \(H_i-a_i+1\) |
| \(c\) | \(H_i-a_i\) | \(L_i+a_i-1\) |
| \(g\) | \(L_i\) | \(H_i\) |

The upper sign is \((-1)^{n_i^++1}\) on the first plane row and
\((-1)^{n_i^+}\) on the second. The lower signs use \(n_i^-\)
in place of \(n_i^+\).

## Rank-one conditions, including zero entries

Use \(B_i=K_iS\) and let \(G_i\) be the cyclic rotation starting with
\(B_i\). Its first two diagonal entries are reciprocal because it is
\(J\)-self-adjoint. Also \(B_{i-1}e_2=e_1\), so
\((G_i)_{22}=(G_{i-1})_{11}\) by cyclic conjugation and the isometry
equation. Write \(D_i=1-(G_i)_{11}\). The leading two-by-two minor
of the rank-one matrix \(I-G_i\) gives
\[
 D_iD_{i-1}=(G_i)_{12}\overline{(G_i)_{12}}.
\]
At \(z=-1\), each \(K_i\) has first and second diagonal entries \(1\)
and no off-diagonal entry. Here \(T\) is diagonal with second
entry \(1\), and the total \(A\)-exponent is zero in each arc.
Six swaps give \((G_i)_{11}=1\) at \(z=-1\). Thus \(D_i=0\) if
and only if \((G_i)_{11}\) is constant. Set \(E_i=0\) in this case.
For nonconstant \((G_i)_{11}\), let \(E_i=\deg D_i=\deg (G_i)_{11}>0\)
by reciprocity. These conventions let us read \(E_i\) from either
end of the diagonal support, with outward degrees truncated at zero.

If \(E_i\) and \(E_{i-1}\) are positive, the off-diagonal entry is
nonzero and its span is exactly \(E_i+E_{i-1}\), since the highest
degree of the norm of a nonzero Laurent polynomial is its span.
If either is zero, \(D_iD_{i-1}=0\), so \((G_i)_{12}=0\) in the
Laurent domain. The latter case therefore demands cancellation of
both of its two outer coefficients in either direction.

## Exact unbounded feasibility check

The matrix \(B_i\) has rows \((0,1,0),(d,0,b),(c,0,g)\).
The replay generates the entry paths in each rotation of six
such matrices, for entries \((1,1)\) and \((1,2)\). At each end, a
path has degree \(p\) equal to the sum of its factor degrees, sign
\(\sigma\) equal to the product of its signs, and relative second
coefficient \(\kappa\) equal to the sum of its factor weights.
The swap entry \(1\) has weight zero.

Let \(p_0\) be the maximum path degree. The leading coefficient of
the whole entry at \(p_0\) is the sum of \(\sigma\) over paths of
degree \(p_0\). Its coefficient one degree behind is the sum of
\(\sigma\kappa\) over those paths plus the sum of \(\sigma\) over
paths with degree \(p_0-1\). If either coefficient survives, the
first surviving one fixes the endpoint. If both vanish, the
outward degree can be any value at most \(p_0-2\). This deliberately
allows arbitrarily deep cancellation. A zero off-diagonal entry is
permitted if both tests vanish at both ends. These are necessary
conditions and are only used in that direction.

The generator encodes the displayed count bounds, alternating-word
parity, path degrees, two coefficients and rank-one conditions as
quantifier-free linear integer arithmetic. All sign choices are
Boolean or finite conditionals, and the count parities use only
modulo \(2\). Z3 reports unsatisfiable. This excludes the full
six-gap case by the reduction above, including the zero-entry cases.
There are no word-length or arc-count bounds in the query.

The separate direct Laurent replay checks both coefficients in
96,000 endpoint pairs from 24,000 rotations of 4,000 exact products.
The elimination is an external exact SMT check. The pinned Lean
cyclic reflection theorem connects gap exclusions to the challenge
criterion, and the remaining larger gap counts are still open.

Replay from the repository root with `python3 notes/fold-six-reflection-gaps/check_support.py`
using the Z3 shared library. Use `--smtlib FILE` to emit the query for
a separate SMT-LIB solver. Run the Laurent calibration with
`python3 notes/fold-six-reflection-gaps/check_endpoints.py`.
