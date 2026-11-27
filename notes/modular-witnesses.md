# Published modular Burau kernel witnesses

The three braids act as the identity over their respective Laurent rings
$\mathbb F_p[t,t^{-1}]$. An exact integral coefficient separates each matrix from the identity over $\mathbb Z[t,t^{-1}]$. The Artin action independently certifies braid nontriviality.

## Source words and conventions

Use the products of the column matrices in `Statement.lean` in the written Artin order, and write $[a,b]=aba^{-1}b^{-1}$. The complete signed words are constructed from the source data in `notes/modular-witnesses.py` and `Proofs/ModularWitnesses.lean`.

- **Modulo 2.** Put $x=\sigma_1\sigma_2\sigma_3$ and $y=x\sigma_1$. Use $[x,yxy]^4$, the $i=1$ case of the fourth relation in Cooper–Long's Theorem 1.4. The matrix of $x$ printed in their Lemma 2.2 is the negative of the challenge matrix and their matrix of $y$ agrees entry by entry. The matrices of both words agree after reduction modulo 2. [Cooper–Long, 1997, Theorem 1.4 and Lemma 2.2](https://web.math.ucsb.edu/~long/pubpdf/modtwo.pdf)
- **Modulo 3.** Use the 72-letter relation in $x,y$ on page 132 of Cooper–Long, with the same definitions of $x,y$. The uppercase tokens `X` and `Y` stand for the inverse letters. All 72 tokens were checked against the original arXiv TeX source, which distinguishes the printed overbars. The exact replay in the challenge convention gives the identity over $\mathbb F_3[t,t^{-1}]$. The exponent sum is zero, and the word requires no central adjustment. [Cooper–Long, 1998, pp. 129 and 132](https://arxiv.org/pdf/math/9810191)
- **Modulo 5.** Use $\kappa=\Delta^{-27}\sigma$ from Gibson–Williamson–Yacobi, with their 162-letter positive word $\sigma$ and $\Delta=\sigma_1\sigma_2\sigma_1\sigma_3\sigma_2\sigma_1$. The latter is the positive lift of the longest permutation. Substitute $t=v^2$ and let $D=\operatorname{diag}(1,-v,v^2)$. Then $D^{-1}\rho(\sigma_i)|_{t=v^2}D$ is their generator matrix for each $i$. This change of variables injects the Laurent coefficient rings, since different integer powers of $t$ map to different even powers of $v$. [Gibson–Williamson–Yacobi, arXiv:2310.02403v1, §§2 and 5](https://arxiv.org/html/2310.02403v1#S5)

All three checks use the source word order with the stated Artin generator indexing. Negative Artin letters use the inverse of the corresponding integral generator matrix. The replay cancels adjacent inverse letters in the source expansions. The Lean definitions use the source expansions directly.

## Exact certificates

The integral replay uses dictionaries of integer Laurent coefficients. Its modular check tests divisibility of every coefficient of the difference from the identity. The displayed coefficient positions use 1-based matrix indices.

| Prime | Signed length after free reduction | Nonzero integral coefficient of entry `(1,1)` |
| ---: | ---: | --- |
| 2 | 88 | $[t^{-4}]=8$ |
| 3 | 138 | $[t^{-13}]=18$ |
| 5 | 322 | $[t^{-26}]=625$ |

For an independent nontriviality check, use the Artin action on assignments of four free generators to elements of $S_3$. A positive Artin letter acts on components $i,i+1$ by $(a,b)\mapsto(aba^{-1},a)$, and a negative one by the inverse map $(a,b)\mapsto(b,b^{-1}ab)$. These transformations are bijections, commute on disjoint pairs, and obey the adjacent braid relation. On a triple $(a,b,c)$, both sides of that relation give $(abcb^{-1}a^{-1},aba^{-1},a)$. Apply the braid letters from right to left for ordinary function composition. Any change in an input tuple then proves that the braid is nonidentity. Write $e$ for the identity permutation and $s_{ij}$ for the transposition of $i,j$ in $\{0,1,2\}$.

| Prime | Input tuple | Output tuple |
| ---: | --- | --- |
| 2 | $(e,e,s_{12},s_{01})$ | $(e,e,s_{02},s_{12})$ |
| 3 | $(e,s_{12},s_{12},s_{01})$ | $(e,s_{02},s_{01},s_{12})$ |
| 5 | $(e,s_{12},s_{12},s_{01})$ | $(e,s_{02},s_{02},s_{01})$ |

## Verification

The Lean evaluator performs sparse Laurent addition and monomial multiplication on the rows of the challenge's coefficient-reduced Burau matrices. The soundness lemmas identify each transition with multiplication by the actual signed generator matrix, and lift the row calculation to the whole word. The three equality certificates are checked by kernel reduction with `decide`. The integral coefficient and Artin-action computations are exact Python certificates.

Run `python3 notes/modular-witnesses.py` and, with pinned Lean 4.36.0, `lake build +Proofs.ModularWitnesses` and `lake env leanchecker Proofs.ModularWitnesses`.
