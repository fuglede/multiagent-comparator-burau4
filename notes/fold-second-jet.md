# The quadratic folding filter at \(t=-1\)

[Task](../tasks/fold-second-jet.md) · [First-order filter](fold-first-jet.md)

Use the challenge folding generators \(a=\sigma_3\sigma_1^{-1}\) and
\(b=\sigma_2a\sigma_2^{-1}\). For \(F=\langle a,b\rangle\), write
\(\gamma_1=F\) and \(\gamma_{r+1}=[\gamma_r,F]\).
Mathlib indexes this series from zero, so `FirstJet.layer i` is
\(\gamma_{i+1}\).

The quadratic specialization evaluates Laurent entries at
\(-1+\varepsilon+\delta\) in nested integral dual numbers with
\(\varepsilon^2=\delta^2=0\). The parameter is a unit with inverse
\(-1-(\varepsilon+\delta)-2\varepsilon\delta\). The constant, linear,
and quadratic Taylor coefficients \((p,q,r)\) give
\(p+q(\varepsilon+\delta)+2r\varepsilon\delta\). Since multiplication
by two is injective in \(\mathbb Z\), this detects the ordinary Taylor
coefficients through degree two.

## Collection and the coefficient calculation

Use \([x,y]=xyx^{-1}y^{-1}\), \(c=[a,b]\), \(d=[c,a]\), and
\(e=[c,b]\). The first-order theorem shows that a quadratic identity
word lies in \(\gamma_4\). Modulo \(\gamma_5\), collect a word there
in three powers represented by \([d,a]\), \([d,b]\), and \([e,b]\).
The fourth basic commutator \([e,a]\) agrees with \([d,b]\) in this
quotient. Quadratic coefficients add on \(\gamma_4\) because its
specialized matrices have constant part \(I\) and linear part zero.

The three collection representatives have the first three columns in
the table. The last two are the quadratic images of the weight-five
words \([[d,b],a]\) and \([[d,b],b]\). Entries are coefficients of
\((t+1)^2\) in the zero-based challenge matrix, so the mixed component
in nested dual numbers is twice each displayed entry.

| Entry | \([d,a]\) | \([d,b]\) | \([e,b]\) | \([[d,b],a]\) | \([[d,b],b]\) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `(0,0)` | 0 | −6 | 6 | 0 | 12 |
| `(0,1)` | 18 | −24 | 6 | −12 | 12 |
| `(0,2)` | 0 | 6 | −6 | 0 | −12 |
| `(1,0)` | 0 | 0 | −24 | 0 | 0 |
| `(1,1)` | 0 | −12 | −24 | 0 | 0 |
| `(1,2)` | 0 | 0 | 24 | 0 | 0 |
| `(2,0)` | 0 | −18 | −18 | 0 | 12 |
| `(2,1)` | −6 | −48 | −18 | −12 | 12 |
| `(2,2)` | 0 | 18 | 18 | 0 | −12 |

These five columns are independent. The eight basic weight-five
commutators have quadratic coefficients in the span of the last two,
and all sixteen basic weight-six commutators have identity quadratic
matrix. In the full quadratic calculation, the column for \([e,a]\)
is the column for \([d,b]\) plus \(-3\) and \(3\) times the two
weight-five columns, respectively. Lean verifies normal generation and the quadratic images of the layers
in `Proofs/SecondJetCollection.lean` and `Proofs/SecondJet.lean`. The independence then shows that a
quadratic identity in \(\gamma_4\) has zero weight-four coordinates
and lies in \(\gamma_5\). Every integral identity Laurent matrix
satisfies the quadratic test.

## Strictness

The mixed weight-five word \([[d,b],a]\) has a nonzero quadratic
coefficient. The weight-five word \(w=[[[[a,b],a],a],a]\) has identity
quadratic matrix, but lies outside \(\gamma_6\). To verify its layer,
send \(a\) to dilation by 3 and \(b\) to translation by 1 over
\(\mathbb Z/32\). The first commutator translates by 2. Bracketing a
translation with \(a\) multiplies the displacement by −2, and
bracketing with \(b\) gives zero. Thus the affine action kills the
sixth layer, while \(w\) translates by 16.

The coefficient of \((t+1)^3\) for \(w\) in zero-based entry `(0,1)`
is −6, so \(w\) has nonidentity integral matrix. `Proofs/SecondJetSharp.lean` checks this with three square-zero
variables, whose mixed coefficient is −36. These two examples give the strict inclusions
\(\gamma_6\subsetneq\ker J_2\subsetneq\gamma_5\), where \(J_2\) is the
quadratic specialization.

## A consequence for short alternating words

The stronger containment gives a separate paper exclusion for cyclically
alternating kernel candidates with at most eight syllables. For the
horizontal moment, map \(a\) to \((1,0)\) and \(b\) to \((0,1)\) in the
group of pairs \((P,h)\) with \(P\in\mathbb Z[y,y^{-1}]\), \(h\in\mathbb Z\),
and multiplication \((P,h)(Q,k)=(P+y^h Q,h+k)\). The first coordinate
is the sum of the signed horizontal run lengths weighted by \(y\) to
the run's height. Every commutator has zero height and has \(P(1)=0\),
since evaluation at one is the horizontal exponent sum. Bracketing a pair
\((P,0)\) with a pair of height \(k\) multiplies \(P\) by \(1-y^k\).
Thus for \(\gamma_5\) the first coordinate is divisible by \((y-1)^4\).
Exchanging the two generators gives the vertical statement.

With at most four horizontal and four vertical runs, the first four
Taylor coefficients at 1 force the signed lengths at each distinct
height or horizontal position to sum to zero. This follows from the
Vandermonde matrix on the distinct positions, since the Taylor equations
use the binomial polynomials of degrees zero through three. Each group
of runs at one height needs at least two members. Nonzero vertical
steps change the height at every cyclic edge. The only possible
repetition pattern is therefore four horizontal runs at two alternating
heights. The vertical runs must also use two alternating horizontal
positions. If \(X_i\) is the horizontal position at the end of run
\(i\), the horizontal increments \(X_i-X_{i-1}\) then alternate.
The first and third increments are equal and nonzero, so their sum at
the first height cannot vanish. Single-generator powers have nonzero
exponent sum.

## Replay and proof scope

Run `python3 notes/fold-second-jet.py`. It recomputes the displayed
coefficients from the challenge Laurent matrices, checks independence,
verifies the sixteen basic weight-six identities through degree two,
and checks the cubic coefficient and affine displacement. The short-syllable
consequence above is a paper argument.

## Lean verification

`Burau4.SecondJet.quadratic_kernel_bounds` proves both strict inclusions.
`Burau4.SecondJet.mem_fifth_of_rho_eq_one` gives the integral necessary
condition. The explicit quadratic-blind word is certified by
`Burau4.SecondJet.quadratic_blind_word`.

```sh
lake build Proofs.SecondJetSharp
lake env leanchecker Proofs.SecondJetSharp
lake env lean --stdin <<'LEAN'
import Proofs.SecondJetSharp

#print axioms Burau4.SecondJet.image_fourth
#print axioms Burau4.SecondJet.image_fifth
#print axioms Burau4.SecondJet.kills_sixth
#print axioms Burau4.SecondJet.quadratic_ker_le_fifth
#print axioms Burau4.SecondJet.mem_fifth_of_rho_eq_one
#print axioms Burau4.SecondJet.quadratic_blind_word
#print axioms Burau4.SecondJet.quadratic_kernel_bounds
LEAN
./scripts/check
```

The modules adapt the companion project's `SecondJetCollection.lean`
and `SecondJet.lean` to the challenge generator signs. The checks use
pinned Lean 4.36.0 and only `propext`, `Classical.choice`, and `Quot.sound`.
