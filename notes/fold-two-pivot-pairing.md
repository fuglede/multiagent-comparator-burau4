# Two single-generator vertex pivots at arbitrary stable lengths

Let \(c=b^{-1}ab\) in the folded HNN presentation. Consider a
Britton-reduced path whose interior vertex labels are the identity
except at two turns, where each label is a nonzero power of either
\(a\) or \(c\). Its first-axis pairing is nonzero for arbitrary
stable run lengths and arbitrary nonzero pivot exponents.
The result combines a paper reduction with an exact affine-support
computation. The known one-pivot argument allows arbitrary vertex
words at its one active turn. [One-pivot result](fold-one-pivot-pairing.md)

## From paths to two affine families

Left and right endpoint vertex labels scale the pairing by units.
The negative-unit evaluation forces the signed stable exponent
\(e\) to be \(1\) or \(-1\) for a proposed zero. Thus there is
at least one sign reversal, and a reduced path needs a nontrivial
label at each reversal. There are consequently one or two reversals.
[Signed height and pairing](fold-third-pairing-path.md)

In the normalized matrix frame, the swap \(S\) and the
plane reflection \(E\) satisfy \(B=SE\).
Conjugation by \(E\) fixes the first reference axis, takes \(B\)
to \(B^{-1}\), and takes \(A\) to \((B^{-1}AB)^{-1}\).
It exchanges the two possible stable sign orders and exchanges
the vertex generators up to inversion. Inversion of the entire
word conjugates the first pairing coefficient because the matrix
is a Laurent isometry.

For one reversal, use these symmetries so the negative run
precedes the positive run and the second pivot is in the positive
run. In this order the first label must be \(c^m\), by the
Britton rule. Write the word as
\(b^{-r}c^m b^s j^n b^u\), with \(r,s,u\ge1\) and \(j=a\)
or \(c\). Expanding \(c=b^{-1}ab\) absorbs the shifts in the
neighboring powers of \(b\). The normalized first pairing is
the \((0,0)\) entry of
\[
 B^{e-v-w} A^m B^v A^n B^w
\]
with \((v,w)=(s+1,u)\) for \(j=a\) or \((s,u+1)\) for
\(j=c\). In both cases \(v,w\ge1\) and \(v+w\ge3\).

For two reversals, conjugate by \(E\) if needed so that the signs
are positive, negative, positive. Both pivots are at reversals, so
the word has the form \(b^r a^m b^{-s}c^n b^u\). Substitution gives
the second matrix family
\[
 B^v A^m B^{e-v-w} A^n B^w,qquad (v,w)=(r,u+1).
\]
The replay uses the same lower bounds on \(v,w,v+w\) in both
families and requires \(m,n\ne0\).

## Exact Laurent support

Put \(\lambda=-t,\ \mu=\lambda^{-1}\), and \(D=2+t+t^{-1}\).
The eigenvalues of \(B\) over the Laurent field are
\(1,\lambda,\mu\). The script constructs the three spectral
projectors with denominator \(D\). It verifies that the three
numerators sum to \(DI\) and that multiplication by \(B\)
scales each by its corresponding eigenvalue. This gives the
expansion of \(DB^k\) for every signed integer \(k\).
The matrix of \(A\) is diagonal with eigenvalues
\(\lambda^{-1},\lambda,1\).

Multiplying the three cleared \(B\) factors and the two
diagonal \(A\) factors gives a Laurent numerator with affine
exponents in \((v,w,m,n)\). Partition all four exponents modulo
12. In each residue class take the exact values and first
derivatives at the primitive third, fourth and sixth roots.
The values are constant on each class, and the derivatives are
linear in the four quotient parameters. An incompatible equation
excludes the class.

For a remaining Laurent numerator, choose a nonzero support term.
If the specialization to integer exponents is zero, some opposite
sign term must occupy the same degree. Each such equality is an
integer affine hyperplane. The replay parametrizes all its integer
points, substitutes the constraint and merges coincident terms.
Every branch reduces the number of free parameters. A fixed value
outside the domain for \((v,w,m,n)\) discards the branch.
With one parameter, an integer evaluation at \(t=2\), after a
Laurent degree shift, can reject a residual hyperplane.
An empty Laurent support on a remaining branch would leave a
potential zero and causes the replay to fail.

| Matrix family | Signed exponent | Affine support terms | Residue classes | Support nodes |
| --- | ---: | ---: | ---: | ---: |
| Negative first run | 1 | 495 | 20,736 | 118,307 |
| Negative first run | -1 | 495 | 20,736 | 115,727 |
| Negative middle run | 1 | 495 | 20,736 | 119,276 |
| Negative middle run | -1 | 495 | 20,736 | 114,365 |

All 82,944 classes were excluded. The replay checked the power
formula at seven signed powers and compared 16 direct Laurent
matrices against the affine support in each of the four cases.

```sh
python3 -B notes/fold-two-pivot-pairing.py
python3 -B notes/fold-two-pivot-pairing.py --height -1
python3 -B notes/fold-two-pivot-pairing.py --negative-middle
python3 -B notes/fold-two-pivot-pairing.py --negative-middle --height -1
```

Paths with three or more active turns and paths with more than one
generator in an active label still need separate control.
