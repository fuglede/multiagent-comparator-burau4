# The remaining close two-arc phase differences at seven gaps

Take the normalized seven-gap three/two split with two
arbitrary arcs, and put \(r=a_1-a_3\), \(c=c_1-c_2\).
Every case with \(8\le |c|\le134\) is excluded, with the
other phases and the two arbitrary arcs unrestricted.

Use
\[
 d=-1-z-z^{-1},\qquad \Delta=1-d^2,\qquad
 w=\Delta z^{-c}-d^2+d\Delta z^r .
\]
The norm-two axis must give an overlap factorization
\(a\bar b=w\). The unit-axis criterion excludes either
coordinate being a Laurent unit. The seventh-factor
criterion excludes a coordinate associated to \(\Phi_7\).
The palindrome argument covers \(r=0\), and simultaneous
negation of \(r,c\) reciprocates the overlap and preserves
the axis tests. It remains to take \(r>0\) and both signs
of \(c\). [Axis and palindrome arguments](fold-seven-gap-palindromic-three-connector.md)
[Unit-axis criterion](fold-seven-gap-three-two-unit-axis.md)
[Seventh-factor criterion](fold-seven-gap-three-two-affine-exceptions/seventh-factor.md)

## Two-block tails

Use the degree-six blocks \(C=-(z^3-1)^2\),
\(D=-(z^2-1)^2(z^2+1)\), and the degree-eight block
\(E=-\Phi_3D\). Their coefficient square sums are \(6,4,10\).
For \(c>0\) the ordinary representative of \((z-1)^2w\) is
\[
 F=z^{r+c-1}E+V,\qquad V=D+z^cC,\qquad N=\deg F=r+c+7.
\]
For \(c=-k<0\) and \(r\) sufficiently large the ordinary
representative is
\[
 F=z^{r-1}E+V,\qquad V=C+z^kD,\qquad N=r+7 .
\]
Since \(k\ge8\) or \(c\ge8\), the two summands of \(V\)
are disjoint. When the outer \(E,V\) blocks are separated,
\(F\) has coefficient square sum 20 and extreme coefficients
\(1,-1\).

The exact two-block prefix check is needed for \(8\le c\le52\)
and \(-34\le c\le-8\). The argument uses the earlier sparse
prefix harness. If \(Y\) has the norm of \(F\), normalize
its leading and constant coefficients to \(1,-1\). Its
opposite prefixes of length \(m\) multiply to \(EV\) modulo
\(z^m\) whenever \(N\ge2m-1\). Enumerate the next coefficients
subject to the exact product and the square sum 20.
Every recognized trimmed product \(A_0B_0=EV\) has either
the two prescribed blocks up to signed reversal, consuming
all the weight, or an exact failing Toeplitz matrix of size
at most three. A common trailing zero buffer of length one
less than the matrix size ensures the unknown middle of
the product contributes a positive semidefinite
autocorrelation at the relevant lags. A matching wrong
prefix is discarded only with that buffer. The original
blocks of \(F\) also remain separated at every tested lag.
[Prefix and Toeplitz proof](fold-seven-gap-three-two-close-phase-sums.md)
[Partition enumeration](fold-seven-gap-three-two-short-separation.md)

All 72 sparse prefix searches terminate with no unresolved
states, with a largest list of 4,538 states. For each \(c\),
let \(m\) be the first length where all alternatives are
resolved, and let \(K\) be the largest Toeplitz failure size.
The large \(r\) cutoffs are
\[
 r\ge\max(2m-c-8,7+K)\quad(c>0),\qquad
 r\ge\max(2m-8,7-c+K)\quad(c<0).
\]
The first term gives \(N\ge2m-1\). The second makes
the distance from the high block to the low block at
least \(K\). Hence every same-norm polynomial is the
original or its reversal up to a signed translation.
Reversing an individual irreducible factor preserves the
norm. Varying the multiplicities in each reciprocal factor
pair shows there can be at most one nonreciprocal
irreducible factor, of multiplicity one.

## Remaining tails from separated blocks

When \(c\ge53\) and \(r\ge54\), the order of the three
blocks is \(D,C,E\), and the gaps between the intervals
are \(c-6\) and \(r-7\), both at least 47.
When \(c=-k\), \(k\ge35\), and \(r-k\ge36\), the order
is \(C,D,E\), and the distances \(k-6\) and \(r-k-7\)
are at least 29. These are the order-dependent
separation cutoffs. Thus these tails also admit at
most one nonreciprocal irreducible.
[Three-block separation](fold-seven-gap-three-two-short-separation.md)

## Reciprocal factors

A common Laurent root \(z\) of \(w,\bar w\) has
\(d\Delta\ne0\). Set \(k=|c|\). Then
\[
 H_k(d)=d^4+\Delta^3-d^2\Delta C_k(-1-d)=0,\qquad
 C_k(z+z^{-1})=z^k+z^{-k}.
\]
Indeed \(w=B+d\Delta z^r\) with
\(B=\Delta z^{-c}-d^2\), and both overlap equations
give \(B\bar B=d^2\Delta^2\).
The 127 exact \(H_k\) factorizations give one irreducible
factor after removing the cubic \(d^3+2d^2-d-1\) when
\(7\mid k\). This cubic is present in 18 cases and its
roots give the primitive seventh roots for \(z\).

Each residual irreducible has a real root \(\beta<-3\).
The full \(H_k\) has value \(-287\) at \(-3\) and positive
leading term toward negative infinity, and every root of
the removed cubic lies in \([-3,1]\). Thus a common
root belonging to the residual factor has a conjugate
with \(d=\beta\). Invert the conjugate if needed to take
\(z=t>1\), since the two overlap equations exchange
under inversion. Here
\[
 \left|\frac{-B}{d\Delta}\right|
 =\frac{t^{-c}}{|\beta|}+\frac{|\beta|}{\beta^2-1}.
\]
If \(c>0\), this is less than \(1/3+3/8<1\).
If \(c=-k<0\), it is less than \(t^k/3+3/8<t^k\).
Therefore \(t^r=-B/(d\Delta)\) is impossible in every
large tail above. Only \(\Phi_7\) can be reciprocal in
these tails, and it can occur at most once. The tail
factorizations consequently force a unit coordinate or a
coordinate associated to \(\Phi_7\). The axis criteria
exclude both.

## Finite pairs

The exact replay checks every \(1\le r\) below the corresponding
tail cutoff. There are 21,894 pairs and the greatest checked
\(r\) is 169. Exact factorization and the local norm tests
exclude the 882 pure seventh assignments and all 148
other two-nonunit assignments. Of the latter, 96 fail the
minus-one condition and 52 fail the third-root condition.
[Local norm tests](fold-seven-gap-three-two-finite-search/local-factors.md)

Run from the repository root.

    python3 -B notes/fold-seven-gap-three-two-close-differences/check.py

The replay needs Python, python-flint, and a C++17 compiler.
It uses the shared sparse-prefix harness, common-root polynomial
factorization, and finite-pair checker. The reductions and
inequalities are paper deductions. All enumerations and
factorizations use exact external arithmetic.
