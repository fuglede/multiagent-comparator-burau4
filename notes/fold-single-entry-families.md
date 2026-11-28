# Single-entry search with two unrestricted peripheral powers

Let \(W(w)=\rho(\operatorname{foldFree}(w))\), where the folding generators are \(a=\sigma_3\sigma_1^{-1}\) and \(b=\sigma_2a\sigma_2^{-1}\). Set \(L=b^{-1}aba^{-1}\), \(d=1+t+t^2\), \(c=(1,1+t,d)^{\mathsf T}\), \(P=ce_3^{\mathsf T}\), and \(Q=dI-P\). We test the third-row, first-column entry of
\[
W(w),\qquad w=U L^m M L^n Z,\qquad |U|,|Z|\le R,\quad |M|\le 2R,\quad m,n\in\mathbb Z.
\]
A zero supplies the candidate from `Burau4.SingleEntry.unfaithful_of_entry`. The candidate is nonidentity exactly when the shear \(\tau\) fails to fix \(w\), with \(\tau(a)=a\) and \(\tau(b)=a^{-1}b\). See the [single-entry pairing criterion](single-entry-search.md) for the folded commutator and shear criterion.

## Splitting and four affine modes

Split a freely reduced middle tile into \(M=VY^{-1}\), with \(|V|,|Y|\le R\), and put \(Z=X^{-1}\). Then
\[
w=(U L^m V)(X L^{-n}Y)^{-1}.
\]
The exact formula \(dt^{4k} W(L)^k=P+t^{6k}Q\), for all \(k\in\mathbb Z\), follows from the two projector identities over the rational function field. All entries used after clearing \(d\) lie in the integral Laurent ring. Thus the scaled single-entry expression is
\[
 d^2t^{4(m+n)}(W(w))_{31}
 = e_3^{\mathsf T}W(U)(P+t^{6m}Q)W(V)W(Y)^{-1}(P+t^{6n}Q)W(X)^{-1}e_1.
\]
For a fixed ordered family pair, the four coefficient polynomials are dot products between two exact row modes and two exact column modes. Their exponents are shifted by \(0,6m,6n,6(m+n)\). The multiplier on the left is nonzero, so this expression has precisely the desired Laurent zero set.

Use shortest representatives of \(\langle L\rangle g\) for all four tiles, as in the projective-row search. The peripheral eigenvalue at the left row is \(t^{-4}\) and that at the right column \(e_1\) is \(t^2\). Replacing the outer tiles \(U,X\) on the left by peripheral multiples therefore preserves the zero. Since \(\tau(L)=L\), it also preserves whether \(\tau(w)=w\). Replacing \(V,Y\) on the left by peripheral multiples translates one of the integer exponents. Thus the whole template range remains covered. The pairs are ordered because the single-entry test involves a row on one side and a column on the other. If two pairs give exactly the same reduced three tiles \((U,\operatorname{red}(VY^{-1}),X^{-1})\), their exact polynomials and free candidates coincide at every \((m,n)\), so only one needs the exact solver.

## Finite sieves

At \(t=-1\), the third-row, first-column entry of \(W(w)\) is \(-b(w)\), where \(b(w)\) is the signed \(b\)-exponent sum. Therefore the row family \((U,V)\) and column family \((X,Y)\) must have equal signed \(b\)-sums. The replay also computes their projective row and column at the primitive sixth root \(16674\) in \(\mathbb F_{65521}\). Here \(d=2t\ne0\) and \(W(L)=t^{-4}I\). Consequently the specializations of \(W(a),W(b)\) commute in the projective linear group. When the signed \(b\)-sums match, \(W(w)\) specializes projectively to a power of \(W(a)\), preserving the line of \(e_1\). Thus the sixth-root pairing adds no exclusions for this single-entry criterion. It serves as a check of the pairing orientation in the replay.

At \(t=2\) over \(\mathbb F_{65537}\) we have \(2^{16}=-1\), so the parameters \(\alpha=t^{6m}\), \(\beta=t^{6n}\) lie in a cyclic group of order 16. For each of the 16 values of \(\alpha\), the specialized dot product is affine in \(\beta\). If its slope is nonzero, solve the equation and require the unique \(\beta\) in the subgroup. If the slope vanishes, exactly a zero constant permits a solution. Hence the finite test discards no exact Laurent zero, including negative insertions. It compares all residue pairs implicitly without a bound on the integer powers.

## Exact zero sets and free witnesses

The affine support solver first imposes necessary value and derivative constraints at \(t=\pm1\). It branches on an equality of Laurent degrees involving a nonzero term and a term of distinct slope. Every exact zero makes that term share a degree with another term, so the list is exhaustive. Unimodular integer elimination handles each equality and reduces dimension. Substitution drops canceled coefficients. The resulting maximal affine lattices give the full exact zero set for the two insertions.

To check whether every parameter in one lattice has trivial candidate, compare the images of \(w\) and \(\tau(w)\) in the faithful two-generator real representation with upper and lower unipotent matrices of off-diagonal entry 2. The image of \(L\) has eigenvalues \(9\pm4\sqrt5\), and \(\tau\) fixes \(L\), so the difference expands in at most four exponential slopes \((\pm1,\pm1)\). Restrict the slopes to the basis of the solution lattice and choose an integer line direction that separates the distinct slopes. Along the line, Vandermonde on the different exponential bases shows that checking the first \(s\) integer points, one per distinct slope, decides equality everywhere in the lattice. Rank zero uses just its point. The check at each tested point is free reduction of the full folded candidate. A nontrivial candidate triggers direct evaluation of the exact Laurent Artin and folded commutator matrices.

## Replay

Run these commands from the repository root. The replay reuses the landed Laurent arithmetic and the exact single-entry candidate check.

```sh
python3 -B notes/fold-single-entry-families/single_family_pairs.py --tile-radius 3
```

The driver checks 5,625 ordered parameter comparisons for radius one using 2,303 distinct direct Laurent words. This includes all small positive and negative insertions, the finite necessary tests, and exact zero-lattice membership. It verifies the shear test on every free candidate sample. At radius 3 the output is as follows.

| Canonical tiles | Families per side | Equal signed-b pairs | Sixth-root incidence | Subgroup survivors | Distinct exact templates | Exact nonempty | Free candidate checks | Witnesses |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 48 | 2,304 | 743,824 | 743,824 | 219,321 | 71,238 | 68,234 | 105,890 | 0 |

The search returned 4,288 planes, 24,580 lines, and 39,366 points, and 3,004 templates had empty exact zero sets. The default Python replay took 19.7 seconds. Therefore every zero in these templates, through endpoint length 3 and middle length 6, fixes the shear. This is an exact external search result with unrestricted \(m,n\), using the landed Lean single-entry criterion.

## Coupled residue lift and right-end quotient

For the larger run use \(H=\langle a,c\rangle\), where here \(c=b^{-1}ab=La\) is a folding word. This group fixes the shear pointwise. Direct Laurent checks give \(W(a)e_1=-t^{-1}e_1\) and \(W(c)e_1=-t e_1\). Thus replacing the right family prefix \(X\) by a left \(H\)-multiple scales the tested entry by a unit and preserves the exact shear discrepancy \(w\tau(w)^{-1}\), because it multiplies \(w\) on the right by an element fixed by \(\tau\).

A bounded representative for \(HX\) is obtained by repeatedly stripping a leading \(a\)-run and stripping leading \(b^{-1}a^k b=c^k\). If a maximal prefix \(b^{-1}a^k\) instead ends the word or is followed by \(b^{-1}\), rewrite it as \(c^k b^{-1}\) and strip \(c^k\). Every strip shortens the word. The retained possibilities are the empty word, a word beginning in \(b\), the word \(b^{-1}\), or a word beginning in \(b^{-1}b^{-1}\). This suffices for coverage and leaves 55 right endpoint tiles at radius 4. The other three tiles continue to use the peripheral quotient.

The C++ sieve uses the first subgroup test at \(t=2\) modulo \(65537\) and a second at \(t=3^{(998244353-1)/64}\) modulo \(998244353\). The latter parameter has order 64, verified by its 32nd power being \(-1\). Its sixth power has order 32. Whenever the first field admits \((m,n)\) modulo 16, the checker tests its four lifts modulo 32 in the second field. A first-field zero slope and origin permit every second exponent residue, so both lifts of the first exponent and all 32 second exponent residues are considered. A genuine Laurent zero has compatible residues and survives. Signed \(b\)-sums supply the first grouping, since the sixth-root check is redundant there.

Before solving the Laurent equation, the exact free-group test can skip a whole template when the shear fixes \(ULU^{-1}\), \(X L X^{-1}\), and \(UMX^{-1}\). Indeed
\[
UL^mML^nX^{-1}=(UL^mU^{-1})(UMX^{-1})(XL^nX^{-1}),
\]
so then all words have trivial candidate. For retained templates, the same exact support and shear checks run as in the Python pilot. The native residue sieve compares all its outputs with the Python implementation over the 5,025 ordered radius-2 pairs.

```sh
family_sources="$PWD/notes/fold-single-entry-families"
family_replay=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$family_sources/lift_incidence.cpp" -o "$family_replay/lift-incidence"
python3 -B "$family_sources/single_family_lift.py" --tile-radius 4 --binary "$family_replay/lift-incidence"
```

The complete radius-4 replay took 3 minutes 5.9 seconds. It tested 17,892,832 signed-\(b\) ordered pairs. The coupled residue sieve retained 787,462 pairs representing 213,635 distinct templates. Of those, 3,888 were shear-fixed for all exponents, leaving 209,747 exact solves. The exact zero sets of the latter consisted of 56,274 lines and 153,473 points. All 266,199 tested samples were shear-fixed and there was no witness. This excludes nontrivial single-entry candidates with endpoint lengths at most 4 and middle length at most 8, at all integer exponents.

## Exact first-jet shortcut

For one signed-\(b\) family pair, write the scaled left row as \(r_0(t)+t^{6m}r_1(t)\) and the right column as \(c_0(t)+t^{6n}c_1(t)\). At \(s=\pm1\), the values of both powers are one and their derivatives are \(6sm\) and \(6sn\). Thus evaluating the value and derivative of the dot product at each \(s\) gives a necessary affine integer locus in \((m,n)\). Its coefficients can be precomputed from the tile matrices and their first derivatives without Laurent multiplication for each template. Integer elimination gives the full necessary locus. If it is empty, the template has no exact zero. If the finite Vandermonde test certifies shear fixedness everywhere on the necessary locus, every exact zero there is harmless. If a sample exponent is too large for the inexpensive free-word test, the replay keeps the template for exact solving.

For the remaining templates, the alternate exact solver restricts the full Laurent equation to the first-jet locus. Its branching rule uses the fact that the minimum Laurent degree of a sum of affine modes can vanish only if at least two modes share that minimum. The mode minima are affine functions of the remaining lattice parameters. Branch over all ties, eliminate the corresponding integer equation, and recurse after cancellation. Each branch reduces the number of parameters. The same maximal affine-lattice and free-witness verification finishes the check.

```sh
python3 -B "$family_sources/single_family_fast.py" --tile-radius 4 --compare-exact-solvers --binary "$family_replay/lift-incidence"
```

The two-field output, first-jet formulas, and exact slope restrictions are calibrated using 5,025 modular and 2,625 direct bounded comparisons in addition to the Python pilot's 5,625 comparisons. A radius-4 jet prepass certified that every point in the necessary locus was shear-fixed for 159,759 of 213,635 templates, leaving 53,876 for exact Laurent elimination in the accelerated replay.

## Canonical middle split and disjoint partitions

If a pair \((V,Y)\) gives the reduced middle word \(M=\operatorname{red}(VY^{-1})\) with some cancellation, delete the common suffix of \(V\) and \(Y\). The remaining words are prefixes of canonical peripheral representatives, so remain canonical. They give the same \(M\) without cancellation and with unchanged insertion parameters. For every such \(M\), pick the shortest left half among its no-cancellation splits with both halves canonical and of length at most the tile radius.

The C++ checker recognizes this split from the lengths, last letters, and forbidden prefix extensions. First require no shared last letter for two nonempty halves. If the left half is empty or the right half already has maximum length, it is shortest. Otherwise moving one letter from the left to the right appends the inverse of that last left letter to the right half. This blocks a shorter valid split exactly when the extension introduces one of the forbidden prefixes `Ba` and `aBA`. A blocked prefix remains blocked by extending further. Removing more letters from the left cannot obstruct its canonical form. Thus the condition selects exactly one pair of middle halves for each reduced template.

Changing to this split preserves the exact Laurent equation and each specialized residue equation, because \(W(V)W(Y)^{-1}=W(M)\). It can change the common signed \(b\)-sum of the two families but preserves equality of those sums. Consequently every template has one assignment to a signed-\(b\) bucket and one row index. Partition each bucket's row indices by their residue modulo the number of workers to obtain disjoint searches. No per-template deduplication is required across workers.

At radius 4, canonical and unrestricted residue enumeration give the same set of 213,635 distinct templates, with exactly one occurrence per canonical template. The two exact support solvers independently agreed on all 53,876 templates remaining after the first-jet cutoff. Every retained exact zero was shear-fixed. The separate radius-5 finite calibration without the canonical split had 1,250,726,096 equal signed-\(b\) pairs and 12,477,869 coupled residue pairs, representing 2,970,664 distinct templates.

```sh
python3 -B "$family_sources/check_canonical_splits.py" --binary "$family_replay/lift-incidence"
python3 -B "$family_sources/single_family_fast.py" --tile-radius 4 --canonical-splits --binary "$family_replay/lift-incidence"
(
    cd "$family_replay" || exit 1
    family_pids=()
    for shard in 0 1 2 3; do
        python3 -B "$family_sources/single_family_fast.py" --tile-radius 5 --canonical-splits --partition "$shard" 4 > "fast5-$shard.txt" &
        family_pids+=("$!")
    done
    for family_pid in "${family_pids[@]}"; do
        wait "$family_pid" || exit 1
    done
    python3 -B "$family_sources/summarize_shards.py"
)
```

All four radius-5 shards completed. The slowest took 4 minutes 49.6 seconds. The aggregator verified the full signed-\(b\) count and the distinct template count against the separate unpartitioned finite run.

| Endpoint radius | Middle radius | Signed-\(b\) pairs | Canonical residue templates | First-jet loci entirely shear-fixed | Remaining exact templates | Free candidate checks | Witnesses |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 8 | 17,892,832 | 213,635 | 159,759 | 53,876 | 56,900 | 0 |
| 5 | 10 | 1,250,726,096 | 2,970,664 | 2,192,092 | 778,572 | 830,138 | 0 |

The remaining radius-5 exact sets consist of 51,524 lines and 727,048 points. They contribute no nontrivial shear commutator. Together with the first-jet shortcut this excludes every nontrivial candidate in the stated tile bounds, with all integer exponents allowed. The aggregator validates each completed shard and reports the combined counts.
