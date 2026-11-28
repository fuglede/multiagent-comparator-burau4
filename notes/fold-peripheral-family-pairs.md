# Exact two-insertion search by area-normalized row collisions

Let \(W(w)\) be the reduced Burau matrix of the folding word \(w\) in the challenge basis \(a=\sigma_3\sigma_1^{-1}\), \(b=\sigma_2a\sigma_2^{-1}\). Set \(L=b^{-1}aba^{-1}\) and \(r(w)=e_3^{\mathsf T}W(w)\). This replay determines whether any word
\[
U L^m M L^n W,
\qquad |U|,|W|\le R,\quad |M|\le 2R,\quad m,n\in\mathbb{Z},
\]
has \(r(w)_1=r(w)_2=0\) and lies outside \(\langle L\rangle\). Each length is freely reduced. The exponents are unrestricted and can be negative or zero. A word satisfying both tests gives a nontrivial kernel commutator with \((\sigma_2\sigma_1)^3\) by `Burau4.SingleEntry.rho_commutes_disk_iff` and `fold_commutes_disk_iff`. See the [projective-row criterion](fold-projective-row.md).

## Affine family coordinates

The Heisenberg signed area satisfies \(q(uv)=q(u)+q(v)+a(u)b(v)\), where \(a,b\) denote signed exponent sums. We use the area normalization result from [fold-row-area](fold-row-area.md). It identifies projective row equality with ordinary equality of \(R(w)=t^{4q(w)}r(w)\). In detail, projectively equal rows make \(uv^{-1}\) a projective stabilizer. Specialization at \(-1\) gives the last row \((-b,-a-b,1+b)\) for exponent sums \((a,b)\), forcing both to vanish for a stabilizer. The Laurent unit row eigenvalue of a stabilizer is \(t^{-4q}\) by the Heisenberg first derivative at \(-1\) and Squier form. The multiplication law then gives \(R(u)=R(v)\). Ordinary equality of these normalized rows also gives projective equality by rescaling with unit monomials.

Put \(d=1+t+t^2\), \(c=(1,1+t,d)^{\mathsf T}\), \(P=c e_3^{\mathsf T}\) and \(Q=dI-P\). The exact projector identity is
\[
d t^{4m} W(L)^m=P+t^{6m}Q.
\]
The checked generator identity and \(P^2=dP\), \(Q^2=dQ\), \(PQ=QP=0\) give the power identity over \(\mathbb Q(t)\) for all integers, and both sides are Laurent matrices. Since \(a(L)=b(L)=0\) and \(q(L)=1\), the signed area of \(U L^m V\) is \(q(UV)+m\). Thus
\[
d R(U L^m V)=O_{UV}+t^{6m} D_{UV},
\quad (O_{UV},D_{UV})=t^{4q(UV)}e_3^{\mathsf T} W(U)(P,Q)W(V).
\]
Here the notation means one row with \(P\) and one with \(Q\). Multiplication by \(d\) is injective in the Laurent ring. For two families the exact equality problem is
\[
(O_{UV}-O_{XY})+t^{6m}D_{UV}-t^{6n}D_{XY}=0.
\]
It has three affine exponent modes in two integer parameters.

## Coverage and normalization of tiles

If \(M=VY^{-1}\) and \(W=X^{-1}\), the original template is the relative word \((U L^m V)(X L^{-n}Y)^{-1}\). Every middle tile of length at most \(2R\) can be split this way with \(|V|,|Y|\le R\), by splitting after the first \(\min(R,|M|)\) letters. Conversely, two families with four tiles of radius \(R\) give just such a template by reduction.

We use shortest representatives for cosets \(\langle L\rangle g\), as in the projective row ball proof. The excluded initial segments are `Ba` and `aBA`, where upper case means inverse. Multiplication by the opposite peripheral power shortens any three-letter overlap, and the two-letter `Ba` tie is assigned to the `aB` representative. Because \(L\) is cyclically reduced, any greater absolute peripheral power increases length for a retained representative. Replacing \(U\) or \(X\) by a left peripheral multiple preserves the normalized row and multiplies the relative word on the outside by a peripheral power. This preserves membership in \(\langle L\rangle\). Replacing \(V\) or \(Y\) on the left by a peripheral multiple just translates the corresponding unrestricted exponent. The four tiles can therefore be chosen among the retained representatives. Self-pairs are included since equality at different parameters is possible in a constant family.

## Finite sieves and exact solution

First require equal signed exponent sums and equal \(R(UV)\) in \(\mathbb F_{65521}\) at \(t=16674\), a primitive sixth root. The affine formula gives \(R(UL^mV)=R(UV)\) in this specialization because \(t^{6m}=1\) and \(d\ne0\). Equal family values must be in the same bucket.

At \(t=5\) over \(\mathbb F_{1000000007}\), compare the affine lines with origins \(O\) and directions \(D\). If the directions have rank two, a nonzero two-coordinate minor determines the two parameters. Check the unused coordinate by cross multiplication and require both affine parameters to be nonzero, since each is a power of 5. If the directions have rank one, use the cross product with the origin difference to test consistency. At rank zero require equal origins. Rank-one checks can pass even when one necessary parameter vanishes, which merely sends an extra pair to the exact solver. The C++ implementation performs this same test and emits only surviving pairs, one bucket at a time.

If the directions are independent at the generic finite specialization, they are independent over \(\mathbb Q(t)\). For such a pair, when \(UV\) and \(XY\) share their shortest representative, equality at \((m,n)=(0,0)\) is exact. Independence forces \(t^{6m}=t^{6n}=1\), so that the pair has only this peripheral collision.

The remaining finite survivors go through the exact solver in `affine_peripheral_search.py`, with vector coefficients of width three. The Laurent value and derivative at \(t=\pm1\) first impose necessary affine integer equalities. For any surviving affine lattice, select a nonzero coefficient term. Any zero polynomial must give the selected term another term of the same Laurent exponent and a different slope. Branch over those finitely many affine equalities and propagate each via unimodular integer elimination. Each branch imposes a rank drop, so the complete feasible zero set is a finite union of affine integer lattices. Every terminal lattice gives identically zero coefficients. Affine-span deduplication is valid because all lattices consist of every integer point in the corresponding rational affine space.

For each solution lattice, `points_on_family` tests peripheral membership by a finite exact Vandermonde argument. Embed the two free generators as the two real unipotent matrices with off-diagonal entry 2, upper and lower respectively. Each nonzero power maps the other open ping-pong region strictly into its own, for the two regions \(|x|>|y|\) and \(|x|<|y|\), so this representation is faithful. The matrix of \(L\) has eigenvalues \(9\pm4\sqrt5\). The matrix difference between \(wL\) and \(Lw\) expands along the affine lattice with at most four exponent slopes, those inherited from \((\pm1,\pm1)\) for the two peripheral powers. For positive lattice dimension choose an integral direction separating all distinct restricted slopes. The existence of such a direction follows by avoiding the finitely many roots of nonzero polynomials on directions \((1,N,\ldots)\). Vandermonde on the corresponding distinct real exponential bases shows that commuting at the first \(s\) integer samples, with \(s\) the number of restricted slopes, forces commutation everywhere on the lattice. The same conclusion at rank zero follows from its only point. At each sample the implementation checks the exact Laurent zero and decides peripheral membership by free reduction of \(\theta(w)w^{-1}\), using the cyclic centralizer criterion. Any nonidentity sample triggers an independent Laurent check of the full Artin and folding commutator matrices.

## Reproduction

Run from the repository root. The replay uses the landed Laurent arithmetic in `notes/single-entry-search.py` and `notes/modular-witnesses.py`. Python 3.10 or newer suffices. A C++17 compiler is needed only for the optional faster incidence engine.

```sh
python3 notes/fold-peripheral-family-pairs/family_pairs.py --tile-radius 3
python3 notes/fold-peripheral-family-pairs/family_pairs.py --tile-radius 4
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic notes/fold-peripheral-family-pairs/family_incidence.cpp -o /tmp/burau-family-incidence
python3 notes/fold-peripheral-family-pairs/family_pairs.py --tile-radius 5 --incidence-binary /tmp/burau-family-incidence
python3 -B notes/fold-peripheral-family-pairs/check_extrema.py --tile-radius 4 --incidence-binary /tmp/burau-family-incidence
```

The calibration checks 125 exact family expansions, including negative insertions, and 8,125 bounded parameter comparisons. It verifies that the lattice solver agrees with direct Laurent arithmetic, the finite sieves retain every exact collision, and the relative word has both required row zeros. If a C++ binary is used, every radius-3 incidence candidate is also compared with its Python counterpart. `check_extrema.py` recomputes each exact affine zero union with a different branching rule and without the derivative prefilters. In a zero sum, the minimum Laurent degree of the participating modes must occur in at least two modes. Branching on the equalities of those minima gives an independent test of the zero loci from the earlier branch search, using the same integer-elimination routines.

| Tile radius | Families | First-sieve pairs | Finite incidence pairs | Unique known zero | Other exact nonempty pairs | Exact empty survivors | Free candidate checks | Nonperipheral collisions |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 2,304 | 54,357 | 12,134 | 5,147 | 6,279 | 708 | 12,070 | 0 |
| 4 | 20,736 | 2,904,935 | 160,036 | 68,312 | 69,285 | 22,439 | 119,056 | 0 |
| 5 | 186,624 | 176,251,591 | 2,166,072 | 811,920 | 853,352 | 500,800 | 1,292,373 | 0 |

The exact solver returned respectively 48, 144, and 432 two-dimensional zero families at radii 3, 4, and 5. It returned 3,151, 26,587, and 229,501 one-dimensional zero families and 3,080, 42,554, and 623,419 point families, in addition to the skipped unique base zeros. The two affine solvers agreed on all 92,049 radius-4 comparisons, including calibration, and on a sample of 2,639 radius-5 survivors. The full radius-5 run took 7 minutes 52.7 seconds. Its initial replay used a search-wide cache of the exact Laurent coefficients. The archived script scopes the exact Laurent coefficient cache to the current bucket and reproduced all counts at radii 3, 4, and 5. The row criterion and `Burau4.SingleEntry.sameProjectiveRow_iff_areaNormalizedRow_eq` are Lean-verified. The two-insertion reduction, both sieves, and the completeness of the exact affine and Vandermonde tests are paper arguments. The replay is external exact arithmetic.
