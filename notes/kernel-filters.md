# Integral kernel filters

The challenge uses the column-vector Burau representation over the integral
Laurent ring. Here `t` is its Laurent variable, `s_i` is its positive Artin
generator, and matrix products follow the written order of the braid word.

## Lean certificates

At `t = 1` the four vectors `4 e_i - (1,1,1,1)` in the sum-zero
module have consecutive-difference coordinates
`(3,2,1), (-1,2,1), (-1,-2,1), (-1,-2,-3)`. The specialized matrices
permute the four distinct vectors by adjacent swaps. The action extends
to every braid via the presentation in `Statement/Permutation.lean`.
Thus identity under the generic
representation forces the strand permutation to be the identity.

The determinant argument uses the Artin exponent-sum map. The determinant
of each generator is `-t`, so its square gives the monomial of twice the
exponent sum. The Laurent degree detects the exponent, giving exponent
sum zero for a kernel braid.

The following full-twist substitutions are also kernel-checked in
`Proofs/KernelFilters.lean`. Put
`tau3 = (s1 s2)^3` and `tau4 = (s1 s2 s3)^4`. Their matrices are

```text
rho(tau3) = [[t^3, 0, 1-t], [0, t^3, 1-t^2], [0, 0, 1]]
rho(tau4) = t^4 I
```

The permutation proof adapts the simplex argument in the companion
project's `Burau4/SpectralPermutation.lean` to the challenge definitions.

## Root-of-unity filters

Let `q` be a primitive `d`th root of unity and substitute `t = -q`.
In the proof of Dlugie's Theorem 1.3, let `N` be the normal closure of
`s1^d` and, where listed, `tau3^j`. The projective kernel is
`N · ⟨tau4⟩`. Each listed normal generator specializes to the identity.
An element `n tau4^k` of the projective kernel therefore specializes
to the identity exactly when `t^(4k) = 1`. Its linear kernel is
`N · ⟨tau4^ord(t^4)⟩`.
Dlugie's generator matrices for four strands agree entry by entry with
`Statement.lean`. Every element of the generic kernel belongs to each
row's subgroup, and all eight subgroups have infinite index.
Use `j` on the three-strand twist. The displayed formula in Corollary
1.4 prints `ell` there, while its proof invokes Theorem 1.3 and uses
`j` explicitly. [Dlugie, Theorem 1.3, Lemma 3.2, and §5](https://msp.org/agt/2024/24-5/agt-v24-n5-p13-s.pdf)

| Order of q | Order of t | Half-twist power d | Three-strand power j | Printed ell | Specialized central order | Generic central constraint |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 10 | 5 | omitted | 5 | 5 | 5 |
| 6 | 3 | 6 | omitted | 3 | 3 | 3 |
| 7 | 14 | 7 | 14 | 7 | 7 | 7 |
| 8 | 8 | 8 | 8 | 4 | 2 | 4 |
| 9 | 18 | 9 | 6 | 9 | 9 | 9 |
| 10 | 5 | 10 | 5 | 5 | 5 | 5 |
| 12 | 12 | 12 | 4 | 3 | 3 | 6 |
| 18 | 9 | 18 | 3 | 9 | 9 | 9 |

For a specialized generator matrix `A`, only one row of `A-I` can
be nonzero, and its diagonal entry is `q-1`. Thus
`(A-I)^2 = (q-1)(A-I)`, so `(A-I)(A-qI)=0`. Since `q != 1`,
the matrix is diagonalizable with eigenvalues `q,1,1` and has order
`d`. The order of the scalar `t^4`
is `ord(t)/gcd(ord(t),4)`, giving the specialized central order. At `d = 8` the
specialized four-strand twist is `-I`, so its order is 2. This agrees
with the formula `2d/gcd(2d,(d+2)n)` in the proof of Theorem 1.3,
while the table prints 4 for this row. The residue test uses order 2.
[Dlugie, Theorem 1.3 and §5](https://msp.org/agt/2024/24-5/agt-v24-n5-p13-s.pdf)

### The eighth-root row and the fold

The printed power 4 gives a strictly smaller subgroup than the
specialized kernel with `j = 8`. Compose the split fold with the
three-strand reduced Burau representation at the same `t`. Its two
generator matrices are

```text
a = [[-t, 1], [0, 1]]
b = [[1, 0], [t, -t]]
```

They satisfy the braid relation by multiplication. Lean checks that
`(ab)^3 = t^3 I` using `Burau4.three_strand_burau_full_twist`.
The folded specialization kills `s1^8` and `tau3^8`, so it kills `N`.
The fold sends `tau4` to `(aba)^4 = ((ab)^3)^2`, with image `t^6 I`.
Hence the folded specialization kills `tau4^4`, while `tau4^2` has
image `t^12 I = -I`. This separates `tau4^2` from the printed
subgroup, although the four-strand specialization kills it.

The same argument refines all eight tests for the generic kernel.
The folded specialization kills each row's `N`. Indeed, the folded
half twist retains order `d`, and the folded three-strand twist has
order `ord(t^3)`, which divides every listed finite `j`. Write a
generic kernel braid as `n tau4^k` with `n in N`. The four-strand
specialization gives `t^(4k) = 1`. The Lean fold-containment theorem
`Burau4.rho_ker_le_foldToThree_ker` implies that the folded
specialization is trivial, so `t^(6k) = 1` as well. Together these
give `t^(2k) = 1`. The generic kernel therefore belongs to
`N · ⟨tau4^ord(t^2)⟩`. This gives the last column, which strengthens
the specialized condition at `d = 8` and `d = 12`. The use of the
three-strand specialization in these subgroup comparisons is a paper
argument.

### Three-strand twist orders

In the matrix of `tau3` the upper-left block is `t^3 I` and the bottom-right entry is
`1`. When `t^3 != 1`, the upper-right column in the `k`th power is
the original column times `1 + t^3 + ... + (t^3)^(k-1)`. The order of
the matrix is therefore the order of `t^3`, which gives all the finite
`j` entries. For `d = 6` the upper-right column is nonzero and
`t^3 = 1`, so the matrix has infinite order. For `d = 5` the
three-strand matrix has order 10, but the three-strand twist is omitted
from the normal generators in Theorem 1.3. Dlugie's Remark 5.2 shows
that `tau3^10` already belongs to the subgroup generated by the
conjugates of `s1^5` and the central factor `tau4^5`. [Dlugie, §5](https://msp.org/agt/2024/24-5/agt-v24-n5-p13-s.pdf)

Each row rules out a candidate when any entry of its specialized matrix
differs from the corresponding identity entry. For a reproducible exact
test, map the entries to `Z[q]/Phi_d(q)`, replacing `t^k` by
`(-1)^k q^(k mod d)` for every integer `k`. Compute polynomial
remainders modulo the monic cyclotomic polynomial. A nonzero remainder
for the four-strand or folded three-strand matrices rules out membership
in the integral kernel.
The subgroup containments use the projective kernel descriptions in
Dlugie's proof and the scalar-order calculation above. The listed Lean
results certify the elementary conditions and matrix substitutions.

From the task worktree with pinned Lean 4.36.0, run
`lake build +Proofs.KernelFilters` and
`lake env leanchecker Proofs.KernelFilters`. The command
`python3 notes/kernel-filters.py` independently checks all eight
rows by exact cyclotomic matrix multiplication. At `d = 6` it
checks that `tau3-I` is nonzero and squares to zero, certifying
the infinite order in characteristic zero.
