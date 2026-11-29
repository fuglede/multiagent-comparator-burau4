# Odd reflection words at cyclic length 57

The independent count is 421,389,438,827,491 canonical
turn sequences across 131,072 depth-seventeen prefix shards.
The screen uses the centered height moments, the Taylor
conditions below, and trace one at \(t=-2\) in
\(\mathbb F_{2147483647}\).

The 13,199 nonempty shards sum to the independent
count. Nine words passed the screen. Their integral
Laurent traces have 38 to 52 terms, and original
Artin multiplication gives a nonidentity square for
each. This excludes trace-one words at cyclic
length 57.
[Nonempty shards and survivors](fold-odd-reflection-sweep/length57.tsv)

## A derivative condition at one

Write \(R_0=S\), \(R_1=AS\), and \(R_2=E\) in
the normalized reflection frame. Use the constant
basis \((e_0-e_1,e_0+e_1,e_2)\). At \(t=1\), each
\(R_c\) is diagonal in this basis with minus one just
in coordinate \(c\). An odd word has either one odd
color count or three. In the second case its trace
at one is minus three. A trace-one candidate therefore
has exactly one odd color, say \(c\).

For an invertible matrix function \(F\), let
\(J(F)=F'(1)F(1)^{-1}\). Direct differentiation gives
\[
 J(FG)=J(F)+F(1)J(G)F(1)^{-1}.
\]
The three reflection derivatives in the constant basis
have zero diagonal. Their symmetric off-diagonal entries
are as follows, with zero in every unlisted position.

| Reflection | Pair and entry of its logarithmic derivative |
| --- | --- |
| \(R_0\) | None |
| \(R_1\) | \((0,1)\) has entry \(-1\) |
| \(R_2\) | \((0,2)\) has entry \(1\) and \((1,2)\) entry \(-1\) |

For \(r<s\), take just the subsequence of colors \(r,s\).
Its signed pair count sums \((-1)^j\) over occurrences of
\(s\), using zero-based positions in that subsequence.
The product rule shows that the \((r,s)\) entry of \(J(G)\)
is this count times the corresponding nonzero entry in
the table. The sign from the prefix is minus one to the
number of preceding letters in \(\{r,s\}\).

Trace one forces \(G^2=I\) by the checked half-turn
criterion. At \(t=1\), \(G(1)\) flips only the axis
\(c\). Thus
\(J(G^2)=J(G)+G(1)J(G)G(1)^{-1}\)
has twice the \((r,s)\) entry when \(r,s\) are the
other two colors. The required signed pair count is zero.
[Checked half-turn criterion](fold-half-turn-trace.md)

The condition is equivalent to triviality after deleting
color \(c\) and freely reducing in the two involutions.
Deletion of equal adjacent pairs preserves the signed
sum. A nonempty reduced word with both counts even has
even length and all occurrences of \(s\) in the same
position parity, giving a nonzero sum.

The word `0120120121021` has both centered height
moments zero and fails this derivative condition. Direct
Laurent differentiation checks the condition on 1,023
short reflection products.

## A second-order signed area

Use the formal variable \(t=\exp x\) through order two.
For a matrix with constant part \(D=G(1)\), write
\(G=UD\) so \(U(0)=I\). If \(G^2=I\), then
\(DUD^{-1}=U^{-1}\). Every coefficient of \(\log U\)
is therefore negated by this conjugation.

For a letter \(R_j\), the linear coefficient of
\(\log(R_j(t) R_j(1)^{-1})\) is the matrix in the
table. The quadratic coefficients for \(R_0,R_1\)
are zero. For \(R_2\) the upper entries of the
quadratic coefficient are \(-1/2\) in pair \((0,2)\)
and \(1/2\) in pair \((1,2)\), with opposite lower
entries. This follows by expanding \(s=2+x^2\),
\(1-t=-x-x^2/2\), and \(1-t^{-1}=x-x^2/2\)
and subtracting half the square of the linear part.

In an ordered word, conjugate each letter's
linear and quadratic coefficients by its
constant prefix. The quadratic coefficient
of the product's logarithm is the sum of
the conjugated quadratic coefficients plus
half the sum of commutators of the conjugated
linear coefficients, over pairs of positions
in written order. In the coordinate pair
omitting the odd color \(c\), the direct
quadratic part vanishes when the first-order
test passes. The commutator part in that
coordinate pair is, up to sign and a factor
of one half, the signed area of the two
other pair counts.

More explicitly, let \((u_j,v_j)\) be the signed
increments at position \(j\) for the two pairs
involving \(c\), with the same sign convention as
the first test. The new necessary equality is
\[
 \sum_{i<j}(u_i v_j-v_i u_j)=0.
\]
The two symmetric coordinate-pair matrices have
commutator equal up to sign to the skew matrix
in the omitted pair, which gives the displayed
area. Conjugation by \(D\) fixes that skew matrix,
so its coefficient must vanish.

The word `0120120210201` passes both centered
moments and the first derivative test and has
signed area \(-8\). The exact replay agrees with
the second derivative on all 285 short test
words that pass the first test.

## Packing the suffix records

For known signed suffix and prefix heights, the parity
of the full height equals the parity of the color-two
count. An odd height fixes the omitted color to two.
An even height allows omitted color zero or one.
For each case the signed pair count of the full word
is the sum of the prefix value and a signed suffix value.
The prefix sign depends on its two parities in the pair.
Thus the required suffix value joins the two centered
moments in the lookup key. After a match the code checks
the actual odd color and the combined signed area before
testing a canonical word. The area of the concatenation is
the two appropriately signed local areas plus the cross
product of the two signed count vectors.

At width at most 24 the suffix contains at most twelve
labels of each color. Its centered height is at most
56 in magnitude for search length at most 63.
The linear moment fits in eleven signed bits and the
cubic moment in twenty-three. The signed pair count
uses five bits and the choice at even height uses one.
Together with the suffix code each record fits in 64 bits.
Each left-height index reserves the exact bucket sizes.

The new packed join matched the direct length-43 and
length-47 shard calibrations in both fields at widths 22
and 24, respectively. At one on the length-39 calibration
shard, the two centered moments leave 4,023 words.
Of these, 724 pass the first Taylor test and 79 pass
both. The Taylor tests retain one of the 50 length-55
survivors, whose exact Laurent trace is nonconstant.

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=24 "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/verify_sweep.py" /tmp/reflection-sweep --wide-index 24 --necklaces --moments --indexed --parameter 2147483645 --prime 2147483647
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 57 /tmp/reflection-length57 --prefix-depth 17 --jobs 16 --parameter 2147483645 --prime 2147483647 --moments --indexed --shared-index
```

The archive records one row per nonempty shard and a
dash for an empty survivor list. Each candidate was
checked for canonical rotation, its shard prefix, the
height and Taylor tests, its field trace, and agreement
between the exact trace and the original Artin square.
The shard prefixes are disjoint. Their reaching the
Burnside total also certifies that no word belongs to
any remaining prefix shard.
