# Periodic reflection blocks with arbitrary signed powers

Let \(S_0,S_1,S_2\) be the normalized reflection matrices. A block
is an integer power of either \(S_iS_j\) for distinct colors or
\(S_iS_jS_k\) for three distinct colors. We test products of a
fixed number of such blocks and, optionally, one further reflection.
The exponents are unrestricted integers. The total parity must be odd.
Trace one is equivalent to the matrix being involutive in this parity.
[Reflection model and criterion](fold-odd-reflection-sweep.md)

## Exact Laurent equations

For a pair the annihilating polynomial has roots
\(-t^{-1},1,-t\). For the triple \(012\) and its cyclic rotations the
distinct roots are \(-t^{-2},-t\). For the reversed triple they are
\(-t^2,-t^{-1}\). The replay verifies the annihilating polynomial
on each of the twelve matrices. Lagrange interpolation gives the
spectral projectors and works for all signed powers since the
roots are units in \(\mathbb Q(t)\).

Split each exponent as \(2n+r\) with \(r\in\{0,1\}\). Clearing the
projector denominators turns the trace-minus-one identity into
a finite sum of Laurent terms, each with integer coefficient and
degree affine in the variables \(n\). At \(t=1\) each block has
order dividing two. For fixed parities its value is constant and
its first derivative is affine in \(n\) by the product rule.
The derivative of the square of the whole product is therefore
affine. Its vanishing gives a system of integer linear equations
which is applied before solving the full Laurent equation.

In a nonzero support, any term must meet another of opposite sign
in at least one coordinate for evaluation to cancel it. Two terms
can meet only on an integer affine hyperplane equating their degrees.
The solver branches over all feasible collisions with a chosen term
and repeats on the lower-dimensional lattices. Each branch solves
its equation by a unimodular change of basis. It groups degrees by
the gcd of the differences of the current slopes. All terms within
one such residue shift by the same amount modulo that gcd. This
supersedes the fixed modulus six used for peripheral powers, and
reduces to the same valid residue rule whenever the slopes differ
by multiples of six. The fixtures include \((t^{2n}-t^2)^2\), for
which the degree-residue rule with modulus six would lose \(n=1\).
[Affine support solver](fold-peripheral-family-pairs/affine_peripheral_search.py)

## Checking that the trace-one words are reflections

Use the independent projective action of the three involutions on
the real line by \(x\mapsto 3j-1/(x-3j)\), \(j=0,1,2\).
The intervals \(|x-3j|<1\) give ping-pong, so this action is
faithful on the free product of three groups of order two.
For example, a reduced word sends a point outside all intervals
into the interval of its leftmost letter. The representing matrices
have determinant one. An odd word is projectively involutive if
and only if its matrix has trace zero, by Cayley–Hamilton and the
absence of nontrivial projective scalar matrices in this action.

A pair has absolute trace 11 or 38 and a triple has absolute trace
54. The larger absolute eigenvalue in each case is greater than one
and the smaller is its reciprocal. Their quadratic fields are the
fields of the square roots of 13, 10 and 182. These three square
classes are independent, as seen from the prime factors 5, 7 and
13. The corresponding positive eigenvalue magnitudes are
multiplicatively independent, since an independent Galois sign
change inverts any one of them while fixing the other two.

On a Laurent solution lattice the matrix trace in this action is a
sum of real exponentials with at most two terms per variable block
before multiplying. Signed eigenvalues introduce no new sign
dependence since all variations of an exponent are even. A finite
integer search chooses a direction separating the distinct
restricted slopes. Along that direction the bases are pairwise
distinct by multiplicative independence. If there are \(s\) such
slopes, vanishing at the first \(s\) consecutive integer parameters
implies vanishing throughout the lattice by Vandermonde. The
replay uses free product reduction to test those samples. It also
checks the original integral Artin square whenever a sample has
cyclically reduced length above one.

## Coverage and replay

Template enumeration uses cyclic rotation, inversion, and the
checked global color permutations. Reversing an individual periodic
tile just negates its signed exponent and preserves its parity.
Hence a single representative of each such template suffices.
The optional reflection goes at the end after cyclic rotation.
The replay checks 37 two-block, 318 three-block, and 3,106
four-block templates. The two- and three-block cases give 393
maximal trace-one lattices and 1,103 free reduction samples.
The four-block case gives 4,749 lattices and 18,375 samples.
Every sample cyclically reduces to one reflection. The scope
includes smaller block counts by allowing zero exponents and
places no bounds on the written word length.

The checker compares 192 symbolic matrix evaluations and unit
derivatives with direct Laurent calculations, and 925 bounded
parameters with the exact lattice answers. The peripheral
application checks 125 exact expansions and 8,125
bounded parameter comparisons with the generalized solver.

```sh
python3 -B notes/fold-periodic-reflection-blocks.py --blocks 2 --blocks 3
python3 -B notes/fold-periodic-reflection-blocks.py --blocks 4
python3 -B notes/fold-peripheral-family-pairs/family_pairs.py --tile-radius 1
```

The family exclusion uses exact symbolic computation and the
paper arguments above.
