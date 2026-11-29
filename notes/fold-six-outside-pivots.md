# Six alternating pivots at the two outside heights

For stable exponent \(e=1\), consider the normalized pairing
of six pivots at \(1,-1,1,-1,1,-1\) with nonzero integer
exponents \(m=(a,b,c,d,g,f)\). The pairing is nonzero for
every such choice. The integral frame reflection sends
\(a_h^m\) to \(a_{-h-1}^{-m}\) and \(e\) to \(-e\);
the same conclusion holds at the corresponding outside
heights for \(e=-1\).

This is a paper reduction with an exact rational
polynomial elimination. The replay includes an independent
check of every polynomial used in the elimination against
the original Artin matrices.

## Both extreme Laurent degrees

Remove the terminal stable matrix \(B\), which sends
\(e_0\) to \(e_1\). The pairing becomes entry \((0,1)\)
of the remaining product. Put \(\lambda=-t\),
\(P=(1+\lambda+\lambda^{-1})^2\), and
\(u=(-a,b,-c,d,-g,f)\).
At position \(j\), the inactive axis has scalar
\(\lambda^{u_j}\) and the active block, on the other axis
and coordinate two, is
\[
 I+(\lambda^{-u_j}-1)
   \begin{pmatrix}P&P\\1-P&1-P\end{pmatrix}.
\]
This is the active-plane frame from the
[three-height pairing calculation](fold-second-pairing-jet.md).

To expand entry \((0,1)\), choose an independent subset of
positions \(2,3,4,5\) where the inactive scalar is used.
The endpoints must be active, and adjacent inactive
terms use distinct coordinates. Every allowed choice
determines a unique coordinate at each boundary.
All four entries in an active block have degree
\(2+\max(0,-u_j)\) in \(\lambda\).
An inactive choice can achieve the largest degree
only at some \(u_j\ge2\), where it adds weight \(u_j-2\).
The leading coefficient of the term changes sign for
each inactive choice. Its removed active increment
has leading coefficient \(-1\), and the number of active
rows on coordinate two drops by two. Thus the coefficient
at the degree bound is the all-active sign times
\(\sum_J(-1)^{|J|}\) over the independent subsets of
maximum weight. Inversion \(\lambda\mapsto\lambda^{-1}\)
gives the same test with \(-u\).

If both tests give zero, each of the disjoint sign classes
\(\{j:u_j\ge2\}\) and \(\{j:u_j\le-2\}\) must have
cancellation among its maximizing sets. A class of one
or two positions requires a zero weight for cancellation.
For a class of three with every weight positive, cancellation
requires three consecutive positions with the middle weight
equal to the sum of the other two. Disconnected positive
parts have a fixed cardinality for their maximizing sets.
Both classes are nonempty, so each has at most three
positions.

Reversing the list while swapping heights and negating
the original pivot exponents preserves \((0,1)\).
It reverses the \(u_j\). Simultaneously negating all
pivot exponents preserves the vanishing condition by
Laurent inversion, and negates the \(u_j\).
Using these symmetries, the case containing both a
positive and a negative zero weight gives four possible
pairs. The three-consecutive case with no zero weight
on one side gives the remaining form.

| Condition on \(u\) | Form of \(m\) |
| --- | --- |
| \(u_2=2,\ u_3=-2\) | \((a,2,2,x,y,f)\) |
| \(u_2=2,\ u_4=-2\) | \((a,2,x,-2,y,f)\) |
| \(u_2=2,\ u_5=-2\) | \((a,2,x,y,2,f)\) |
| \(u_3=2,\ u_4=-2\) | \((a,x,-2,-2,y,f)\) |
| \(u_3=u_2+u_4-2,\ u_5=-2\) | \((a,x,2-x-y,y,2,f)\) |

## Exact elimination

Write \(H=a+c+g\) and \(L=ab+(a+c)d\) in the original
exponent notation. If \(H=0\), the
[six-pivot zero-total calculation](fold-second-pairing-jet.md#six-outside-pivots-with-a-vanishing-total)
gives the contradiction. Otherwise the quadratic condition
gives \(f=-L/H\). Since \(f\ne0\), also \(L\ne0\).

In each row of the table, compute the derivatives of
orders three through six at \(\lambda=\exp(v)\), \(v=0\).
Each derivative uses the active block above and the
binomial product rule. Substitute \(f=-L/H\) and clear
denominators. Let \(N\) be the square-free product of
the irreducible factors of \(abcdgHL\) in
\(\mathbb Q[a,x,y]\), with the substitutions in the table.
Any putative zero has \(N\ne0\). Factor the four
derivative numerators, remove factors of \(N\), and keep
the square-free product of the remaining factors in each.
The resulting four polynomials must all vanish.

The rational Gröbner basis of these four polynomials
has, in table order, 9, 5, 7, 10, and 9 elements in graded
reverse lexicographic order. In every case the remainder
of \(N^2\) upon division by the basis is zero. This puts
\(N^2\) in the derivative ideal, contradicting \(N\ne0\).
The choice of basis order does not affect this ideal
membership.

For each row, the symbolic derivatives also agree with
direct original Artin matrix multiplication at the 210
nonnegative integer points in four variables whose
coordinate sum is at most six. The polynomials have
total degree at most six. The values on these points
determine the polynomials, as follows by using products
of binomial polynomials and ordering by total degree.
The replay uses SymPy 1.13.3 for exact multivariate
factorization and ideal arithmetic.

```sh
python3 -B notes/fold-six-outside-pivots.py
```
