# Five stable edges with one two-power pivot

Work in the free folding group \(F(a,b)=\langle a,c,b\mid b^{-1}ab=c\rangle\) with vertex subgroup \(H=\langle a,c\rangle\). Use the integral frame and normalized first pairing \(x(w)=P_1(w)/(-1-t)\) of the [one-pivot reduction](fold-one-pivot-pairing.md). This computation excludes \(x(w)=0\) for Britton-reduced words with five stable letters, one internal vertex label \(a^m c^n\) or \(c^m a^n\) with \(mn\ne 0\), and three other internal labels that are each a single power of \(a\) or \(c\). A continuation power may have exponent zero. At a sign reversal, the single power has the generator that does not pinch and has nonzero exponent. The resulting pairing exclusion applies to the transported first-half-twist commutators in this family by the [outer pairing criterion](fold-outer-pairing.md).

The specialization \(x(w)(-1)=1-\mathrm{bexp}(w)^2\) restricts a possible zero to signed stable sum \(\pm1\). Inversion preserves zero and reverses the stable sum and the order of the two-power label. Endpoint vertex factors multiply the first pairing by Laurent units. We therefore enumerate the ten sign sequences of signed sum \(+1\). For a sign sequence with \(r\) reversals, placing the double label at one of the reversals gives \(2r\,2^{4-r}\) shapes. Placing it at one of the continuations gives \((4-r)2^{4-r}\) shapes. The sum of \((4+r)2^{4-r}\) over the ten sign sequences is 216.

## Projectors and finite residues

Set \(s=t+t^{-1}\), \(p=s-1\), \(q=1-t\), and \(\bar q=1-t^{-1}\). The stable matrix and its inverse are
\[
 B=\begin{pmatrix}0&p&s\bar q\\1&0&0\\0&q&-p\end{pmatrix},
 \qquad
 B^{-1}=\begin{pmatrix}0&1&0\\p&0&s\bar q\\q&0&-p\end{pmatrix}.
\]
The vertex matrices are \(A=\operatorname{diag}(-t^{-1},-t,1)\) and \(C=B^{-1}AB\). Using the three diagonal projectors for \(A\) and their \(B\)-conjugates for \(C\) gives
\[
 F(t,X)=\sum_\alpha f_\alpha(t)X^\alpha,
 \qquad x(w)=F\bigl(t,((-t)^{m_i})_{i=0}^4\bigr).
\]
Here each component of \(\alpha\) is in \(\{-1,0,1\}\), and \(x(w)\) is the first entry of the product of the stable and vertex matrices. The replay compares the projector expansion with independent Laurent Burau multiplication in 648 cases, three per shape, and checks stable length five in each case.

The first native sieve evaluates the normalized pairing at both primitive third and both primitive sixth roots in \(\mathbb F_{1009}\). At each root \((-t)^6=1\). Of \(216\cdot6^5=1{,}679{,}616\) shape and exponent residue cases, 73,476 survive. The fifth-root sieve similarly tests all four primitive fifth roots in \(\mathbb F_{101}\), where \((-t)^{10}=1\). Of \(216\cdot10^5=21{,}600{,}000\) cases, 377,172 survive.

For a modulo-six survivor write \(m=r+6k\). Each candidate integer affine lattice \(k=o+D u\) has fixed exponent parity \(r\bmod 2\). Its exponent image modulo five is \(r+o+D u\). The solver checks intersection with the allowed fifth-root patterns of that parity by row reduction over \(\mathbb F_5\). Every element of the finite-field image lifts to a choice of integer parameters. A failed intersection is sufficient to reject a lattice. Both finite residue sieves test the original normalized pairing.

## Exact Laurent support

Before extracting jets, divide out the common scalar Laurent coefficient factor. Up to a Laurent unit it is
\[
 (t-1)^2(t^2-t+1)(t^2+1)
\]
in 208 shapes, with one more factor \(t^2-t+1\) in the other eight. The solver also removes a formal factor \(X_i-1\) when \(m_i\ne0\) is required. Such a factor occurs in eight shapes and is nonzero for those exponents after specialization. Dividing these factors preserves the zero problem over the integral Laurent domain. The controls reconstruct the unfactored formal polynomial exactly in every shape.

After residue specialization, each term has exponent \(d+\alpha\cdot k\) with all components of \(\alpha\) divisible by six. Exact values and first derivatives at \(\pm1\) and the primitive third and sixth roots give affine integer equations. The solver composes the initial affine substitutions and applies the composite to the Laurent support. If a nonzero term remains, cancellation requires a term of opposite sign with the same evaluated Laurent degree. Terms of the same slope and different degree cannot meet. Each remaining possible match gives an integer hyperplane, and the recursion covers all such hyperplanes by dimension reduction. Empty support is an exact zero family. Each required exponent must be nonzero somewhere on the family, which ensures simultaneous nonzero choices because a finite union of proper affine hyperplanes does not cover \(\mathbb Z^d\). The replay rejects a required exponent fixed to zero before computing the restricted Laurent support. In dimension one it can also evaluate candidates at \(t=2\) first, using exact integer arithmetic after clearing one common power of two.

## Two second-jet certificates

For a faster replay, exclude shapes 52 and 162 in the zero-based order of the generator by exact second jets. Let \(Q(t,X)\) be the scalar-content quotient in one of these shapes. Set \(X_i=(-t)^{m_i}\) and use the logarithmic derivative \(\mathcal D=t\partial_t\) of the specialized Laurent polynomial. The monomial \(c t^d X^\alpha\) contributes \((-1)^d c(d+\alpha\cdot m)^j\) to the \(j\)-th jet at \(t=-1\). The exact symbolic coefficient check gives the following identities.

| Shape | First jet | Second jet under the first-jet equation |
| --- | --- | --- |
| 52 | \(-(m_0+m_2)\) | \(-4m_0m_1\) |
| 162 | \(m_2+m_4\) | \(4m_2m_3\) |

Both powers in each product are required to be nonzero. A zero Laurent polynomial would force both jets to vanish. The [jet replay](fold-five-edge-double-pivot/heavy_jet_check.py) checks the full polynomial identities before taking the first-jet equation into account.

## Reproduction

Run from the repository root with Python 3 and a C++17 compiler.

```sh
notes/fold-five-edge-double-pivot/replay.sh "$(mktemp -d)" 8
```

The second argument sets the number of solver shards. The coverage script checks all process exit codes, the exact case and shape counts per shard, and the two symbolic jet identities. The combined search excludes 214 shapes through the support solver and the other two through the jets.

| Evidence | Count |
| --- | ---: |
| Shapes | 216 |
| Initial modulo-six survivors | 73,476 |
| Initial modulo-ten survivors | 377,172 |
| Modulo-six rows covered by the support solver | 72,684 |
| Visited Laurent support nodes | 207,014 |
| Child lattices rejected by the fifth-root filter | 14,736 |
| Modulo-six rows of the two shapes covered by the second jets | 792 |

An additional scratch replay ran the support solver also on the 792 rows of shapes 52 and 162. It visited 937,612 Laurent nodes and rejected 50,487 child lattices by the fifth-root test. All twelve disjoint partitions returned zero. The fast replay performs the two symbolic checks instead. Its controls compare two whole modulo-six shapes with direct evaluation of the Laurent modes, compare 22,326 fifth-root decisions with independent mode evaluation, and compare 1,000 finite affine intersections and 1,000 Laurent substitutions with direct checks. With zero powers allowed, it also reconstructs an exact Laurent zero in each of the 216 shapes as a positive control.

These are an exact computation and two symbolic deductions for the stated power templates. Arbitrary vertex labels on five-edge paths and the faithfulness of \(B_4\) remain open.
