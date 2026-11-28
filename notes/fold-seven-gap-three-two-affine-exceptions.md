# A finite union of exceptional phase lines in the seven-gap three/two split

In the [normalized seven-gap three/two split](fold-seven-gap-three-two-unit-axis.md), the two first axis coordinates
multiply, after reciprocal conjugation, to
\(w=\Delta z^{-c}+d\Delta z^r-d^2\). The following argument
reduces every remaining identity-square candidate in this split
to a finite union of rational affine lines in \((r,c)\). The
exceptional lines are not computed here.

## Finite affine patterns for equal norms

Use \(F=(z-1)^2w\). Its three terms have fixed coefficient blocks
with coefficient square sums \(4,10,6\), translated by affine
forms in \(r,c\). Its coefficient absolute sum is at most 16,
so its square sum is at most 256 for every specialization.
In fact, the triangle inequality in coefficient Euclidean norm
gives the smaller bound \((2+\sqrt{10}+\sqrt6)^2<64\).
An integer Laurent polynomial \(Y\) with \(Y\bar Y=F\bar F\)
therefore has fewer than 64 nonzero coefficients, each of
absolute value less than eight. Multiplication of \(Y\) by a
monomial does not change its norm.

Fix the number of terms of \(Y\) and their ordered nonzero
coefficients. Introduce their exponent positions as separate
unknowns \(e_i\). Expand both norms, including for \(F\) each
fixed block coefficient as its own term, whether or not
translates happen to collide. Partition the finite list of
exponent differences from both norms according to equality.
Each partition class supplies linear equalities in \(e_i,r,c\)
with integer coefficients. The partition must also have
matching sums of norm coefficients in every class, which
depends only on the finitely many choices of coefficients.
There are finitely many resulting affine rational solution
spaces.

For any such space whose projection on \(r,c\) is
two-dimensional, parameterize the exponent positions by
rational affine forms in independent \(r,c\) and additional
free variables. Treat these affine forms as exponents in the
group algebra of the lattice they generate. Include the
constant exponent \(1\) as a separate variable. The norm
equality now holds symbolically: the terms cancel in each
partition class by construction. To work in an ordinary
Laurent polynomial UFD, clear all denominators in the affine
forms using a common \(M\). The coordinates then lie in a
Laurent ring over \(\mathbb Q\) on \(Z,X,Y\) and auxiliary
variables, and \(F\) lifts, up to a Laurent unit, to
\[
 (Z^M-1)^2
 \bigl(\Delta(Z^M)Y^M+d(Z^M)\Delta(Z^M)X^M-d(Z^M)^2\bigr).
\]
Here we take the independent phase exponents to be \(r,-c\).
All equalities remain valid on specializing the variables at
the original integer tuple, with fractional powers allowed
before substitution. The original lift exponents are integers
at this tuple.

The expression in parentheses is irreducible in this Laurent
ring. Its coefficients as a polynomial in \(X,Y\) have
unit gcd in \(\mathbb Q[Z^{\pm1}]\), since \(d^2\) and
\(1-d^2\) are coprime even after replacing \(z\) by \(Z^M\).
Over the algebraic closure of the coefficient field, viewing
it as a polynomial in \(X\), any simple root of the constant
term as a polynomial in \(Y\) gives a prime for Eisenstein.
It is not reciprocal, since its projected \(X,Y\)-support is
a triangle with three noncollinear vertices. All other
irreducible factors of the displayed \(F\) are reciprocal
cyclotomic polynomials. Unique factorization and the symbolic
norm identity therefore force \(Y\) to be a signed monomial
times \(F\) or \(\bar F\); specialization preserves that
conclusion.

Thus any actual nontrivial equal-norm polynomial requires a
partition space whose projection on \(r,c\) is contained in
an affine line (possibly a point). A factorization with at
least two nonreciprocal irreducible factors gives a nontrivial
same-norm polynomial by reversing one factor of a split
whose other factor is also nonreciprocal. Such a split exists:
if removing one irreducible made the complement reciprocal
for every nonreciprocal irreducible, the reciprocal imbalance
of the entire polynomial would be the contribution of each of
them. They would then all be in the same orientation and
there could only be one. The comparison is invariant under
the reciprocal factor \((z-1)^2\). This proves the finite-line
assertion.

## The only cyclotomic factor is the seventh

If a primitive \(n\)-th root is a zero of \(w\), one may use
\(z=e^{2\pi i/n}\) by Galois conjugation. For \(n\ge8\), set
\(D=-d=1+2\cos(2\pi/n)\ge1+\sqrt2>9/4\). The overlap equation
would require
\[
 |z^{-c}+d z^r|=\frac{D^2}{D^2-1}.
\]
The left side is at least \(D-1\), which exceeds the right
side for \(D\ge9/4\), as follows by multiplying by \(D^2-1\).
For \(n=1,2,3,4\), the overlap is respectively \(7,-1,z^{-c},-1\).
At \(n=6\), the equation is \(z^{-c}-2z^r=-4/3\), contradicting
algebraic integrality. At \(n=5\), \(d^2+d-1=0\), \(\Delta=d\),
and the equation requires \(|1-z^r|=1/|d|<1\). But every
nonzero fifth-root difference has magnitude greater than one.
The \(n=7\) case follows from the [seventh-factor calculation](fold-seven-gap-three-two-affine-exceptions/seventh-factor.md),
with simple factor iff \(7\mid r,c\).


## Noncyclotomic reciprocal factors

Let \(\mathcal W(Z,X,Y)=\Delta(Z)Y+d(Z)\Delta(Z)X-d(Z)^2\).
Its reciprocal \(\mathcal W^\vee(Z,X,Y)=\mathcal W(Z^{-1},X^{-1},Y^{-1})\)
is coprime with it. In fact \(\mathcal W\) is irreducible by the
same primitive-coefficient argument with \(M=1\), and their projected
supports are not translates. Multiply each by a monomial to make it
an ordinary polynomial and strip all coordinate factors, so the two
ordinary polynomials are coprime.

Apply Bombieri, Masser and Zannier's Theorem 4.1 to this fixed
pair and the exponents \((1,r,-c)\). For a non-root-of-unity
\(\alpha\ne0\) satisfying
\(\mathcal W(\alpha,\alpha^r,\alpha^{-c})=\mathcal W^\vee(\alpha,\alpha^r,\alpha^{-c})=0\),
the theorem yields a nonzero vector \((b_0,b_1,b_2)\) with bounded
integer entries and
\(b_0+b_1r-b_2c=0\). The bound depends only on the fixed polynomial
pair. Since \(b_1,b_2\) cannot both vanish, these parameters lie on
one of finitely many rational affine lines. The theorem is also
quoted as Theorem 2.2 by Amoroso, Sombra and Zannier.
[Anomalous Subvarieties, Theorem 4.1](https://doi.org/10.1093/imrn/rnm057)
[Unlikely Intersections and Multiple Roots of Sparse Polynomials, Theorem 2.2](https://arxiv.org/pdf/1412.8059)

An irreducible reciprocal noncyclotomic factor of \(w\) would give
such a common root. Outside the union of these lines and the lines
from the equal-norm argument, \(w\) can have at most one
nonreciprocal irreducible factor and only the simple reciprocal
\(\Phi_7\). Therefore any factorization \(a\bar b=w\) either has a
unit coordinate or has one coordinate associate to \(\Phi_7\).
The all-phase unit-coordinate exclusion and the seventh-factor norm
test eliminate both possibilities. The origin has overlap \(\Phi_7\)
up to a unit and thus also forces a unit coordinate. This proves the
finite-line reduction.

The argument uses paper results, including the cited theorem on
non-torsion points, with exact arithmetic controls for the coefficient
budget and seventh-root inequalities. Run the controls from the
repository root.

    python3 -B notes/fold-seven-gap-three-two-affine-exceptions/check.py

The finite union has not been computed. This result supplies a reduction
of the remaining three/two cases.
