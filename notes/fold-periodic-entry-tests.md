# Laurent row and entry tests for periodic reflection products

Use the three reflection letters and the exact spectral
projectors from the
[periodic reflection calculation](fold-periodic-reflection-blocks.md).
The blocks here are powers of a two-color or three-color
period, with arbitrary signed exponents. A single fixed
reflection may follow the blocks. Each exponent is
written \(2m_i+r_i\), with \(r_i=0\) or \(1\), so its
value at one is fixed along the integer lattice of
the \(m_i\)'s.

## The two Laurent tests

The starting row in the reflection frame is \(p=(0,1,1)\).
The projective row condition is \((pW)_1=0\) and
\((pW)_2=(pW)_3\), with one-based indices. The reflection
word \(201\) has row eigenvalue \(-t^{-2}\), and its
square is the folding peripheral word \(b^{-1}aba^{-1}\).
Thus an odd word can be made even by appending \(201\).
Its row stabilizer is the permitted peripheral subgroup
exactly when the original word lies in \(\langle201\rangle\).
This is the centralizer of \(201\) in the free product
of three involutions, since that cyclically reduced
period has length three and is primitive.
[Projective row criterion](fold-projective-row.md)

The single-entry condition uses only \((pW)_1=0\)
and the template has even length. The original last-row
first entry differs by a Laurent unit. The test word
gives the trivial candidate precisely when the shear
\(a\mapsto a, b\mapsto a^{-1}b\) fixes it. On the
reflection words the shear sends \(0\) to \(010\),
\(1\) to \(0\), and fixes \(2\).
[Single-entry criterion](single-entry-search.md)

For the row test the even word's two signed exponents
vanish by the checked projective row conditions.
For the single entry the signed \(b\)-exponent vanishes.
At \(t=-1\), \(A=I\), and the first column of
\(B^j\) is \((1-j^2,2j-j^2,j^2-j)^{\mathsf T}\), so
the normalized entry specializes to \(j\).
[Specialized powers](fold-hnn-orbit.md)

For either test, the values and first derivatives
of the tested entries at one also vanish. The normalized
matrices of the two- and three-color periods square to
one at \(t=1\). Their squared powers therefore have
first derivatives linear in \(m_i\). These constraints
are exact affine integer equations. The solver applies
the spectral expansions to the projected row, removes
common Laurent factors, and solves the remaining support
equalities on the resulting lattice.

## Checking each entire solution lattice

For a row solution lattice, test commutation with the
primitive peripheral triple in the faithful auxiliary
real projective reflection group. The same separating
direction and Vandermonde argument as in the period
trace test applies to the entries of the matrix
commutator equation. The peripheral triple has nonzero
trace in its determinant-one lift, so projective
commutation gives ordinary commutation of the lifts.

For the entry solution lattice, compare the original
and sheared products in the adjoint representation of
the same auxiliary group. This removes the sign of the
determinant-one lifts. The absolute traces of the
periods and sheared periods are \(11,38,54,407\).
The corresponding positive eigenvalue magnitudes
larger than one lie in the quadratic fields of
square classes \(13,10,182,2045\). These four classes
are independent. Applying sign changes of the square
roots to any product of the eigenvalues equal to one
shows multiplicative independence. Each period factor
in the adjoint has the three modes with exponents
\(-1,0,1\) in the square of its eigenvalue magnitude.
The solver chooses a line in the lattice separating
the distinct exponent slopes of both products and
takes enough samples for the Vandermonde system.

For both tests the sample word equalities use free
reduction of periodic spans. Comparing a prefix and
a reversed suffix needs at most the least common
multiple of their periods to certify an arbitrarily
long matching overlap. This permits unrestricted
exponents even when the auxiliary sample points
would give very long expanded spellings.

## Replays

The row calibration compares 3,600 direct cases with
the exact affine lattices. The entry calibration uses
6,300 direct cases, also comparing the Artin entry and
the shear certificate with the normalized reflection
calculation. The tables count complete template sets
with the specified number of blocks, including
redundant templates. Each of their exact row or entry
solutions gave a trivial braid commutator.

| Test | Blocks | Templates | Affine lattices | Exact samples |
| --- | ---: | ---: | ---: | ---: |
| Projective row | 3 | 6,912 | 1,290 | 2,960 |
| Projective row | 4 | 82,944 | 17,326 | 55,178 |
| Single entry | 3 | 3,240 | 1,628 | 15,200 |
| Single entry | 4 | 40,176 | 23,522 | 439,026 |

The bounds concern the number of blocks. Their signed
exponents are unrestricted.

~~~sh
python3 -B notes/fold-periodic-entry-tests.py row 3
python3 -B notes/fold-periodic-entry-tests.py row 4
python3 -B notes/fold-periodic-entry-tests.py entry 3
python3 -B notes/fold-periodic-entry-tests.py entry 4
~~~
