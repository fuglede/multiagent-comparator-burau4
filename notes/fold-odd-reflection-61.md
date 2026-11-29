# The full sixth-root derivative of an odd reflection square

Let \(G=V S\) be an odd reflection word, with \(S\) the
involution inverting the two folding generators \(a,b\).
Its square is \(W=V\tau(V)\), where \(\tau\) inverts the
generators without reversing the order. Use signed steps
in the coordinates of the \(a,b\) abelianization and
write \((X,Y)\) for the endpoint of \(V\).

## Four residue sums

For a horizontal step of sign \(m\) starting at \((x,y)\),
put \(u=x-\mathbf{1}_{m<0}\). The step contributes \(m\)
to each of three label sums, at the labels \(y,\ y+u,\ y-u\),
respectively. A vertical step of sign \(n\) contributes
\(n\) to a fourth label sum at the label \(x\).
Reduce labels modulo three. Write \(Q_{i,r}\) for the
resulting signed total in row \(i\) and residue \(r\).
Set
\[
(E_0,E_1,E_2,E_3)=(Y,\ Y+X-1,\ Y-X+1,\ X).
\]
A square with integral identity image satisfies
\[
Q_{i,r}=Q_{i,E_i-r}\qquad (r\in\mathbb Z/3,\ 0\le i\le3).
\]
In each row the reflection \(r\mapsto E_i-r\) has one
fixed residue and exchanges the other two.

To derive the conditions, take \(t=\zeta\) a primitive
sixth root and \(\lambda=-\zeta\). The normalized matrix
\(A\) is diagonal with entries \(\lambda^{-1},\lambda,1\),
and \(B\) is monomial with permutation \((0\ 1\ 2)\).
For any folded word of height zero, factor it as the
product of conjugates \(B^h A^m B^{-h}\). In the diagonal
of the logarithmic derivative at \(\zeta\), the terms
from differentiating the two \(B\)-powers cancel.
Conjugating one of those terms by the specialized
diagonal pivot fixes its diagonal. The remaining terms
are \(m(-1,1,0)\) permuted by the \(h\)-th power of
\((0\ 1\ 2)\). Thus the diagonal derivative vanishes
exactly when the three signed height-residue totals
coincide. For \(W\) and its Nielsen changes, their
sum is zero by abelianization.

Apply this test in the original basis, after the
shears \(a\mapsto ab\) and \(a\mapsto ab^{-1}\) fixing
\(b\), and after \(a\mapsto b,\ b\mapsto a^{-1}\).
These Nielsen changes preserve the folding kernel.
For a shear \(a\mapsto ab^s\), the horizontal letter
in the image of a positive step occurs at height
\(y+sx\). For a negative step it occurs at height
\(y+sx-s\). For the corresponding step in \(\tau(V)\),
the starting point is \((X-x,Y-y)\) and its sign is
reversed. The two pivot heights sum to \(Y+sX-s\).
The original basis gives \(s=0\). The change exchanging
the axes gives the fourth row, with a common sign that
does not affect the condition.
[Checked Nielsen changes](../Proofs/Nielsen.lean)

## The full first derivative

At \(\zeta\), \(A^3=B^3=I\) and \(AB=\lambda^{-1}BA\).
The nine matrices \(A^rB^s\) for \(r,s\) modulo three
form a basis. For fixed \(s\) their entries occupy the
same cyclic diagonal, with independent character vectors
as \(r\) varies. The eight matrices with \((r,s)\ne(0,0)\)
span the traceless matrices.

The four Nielsen changes above are realized by conjugation
in the Artin representation at every parameter. In
the notation of the checked Nielsen changes, \(\mathsf{plus}\),
\(\mathsf{minus}\) and \(\mathsf{middle}\) are realized by
braid conjugations. The rotation \(K=(b,a^{-1})\) is
\(\operatorname{conj}_b\circ\mathsf{middle}\circ\mathsf{minus}^2\).
Conjugating \(\mathsf{plus}\) or \(\mathsf{minus}\) by \(K\)
gives the two shears fixing \(b\). The normalized basis
change is invertible at \(\zeta\).

If \(W(\zeta)=I\), a parameter-dependent conjugation
conjugates its first derivative by the specialized
conjugator. The diagonal projection detects the two
coefficients on the line spanned by \((1,0)\) in the
matrix basis just described. Pulling back by each of the
four changes detects one of the four distinct lines in
\(\mathbb F_3^2\). The determinant is one, so the derivative
is traceless. Hence the four conditions together are
equivalent to vanishing of the full first derivative
at \(\zeta\), provided \(W(\zeta)=I\).

## Indexed sweep

The index joins the first residue test by the final height.
The other three exact tests use the recovered suffix
exponent and height before the modular trace evaluation.
The centered height magnitude in a suffix is at most
\(\lvert h_L\rvert+\#\{\text{color two in the suffix}\}\).
Indeed, twice the local height minus the final local height
is the signed sum before the pivot minus the signed sum
after it. This bound is at most 32 for lengths at most 63.
Each color occurs at most thirteen times in a suffix of
even width at most 26. The linear and cubic keys therefore
fit in ten and twenty signed bits. The freed bits encode
the first residue difference modulo a power of two.
The full equality is checked for matching records.

The smaller record layout uses the linear moment as
an array offset within each height bucket. A histogram
sets the endpoints of each linear range, so the linear
value need not be stored in every record. The remaining
fields fit in six bytes. The key uses the low bits of the
cubic moment, with the full cubic recomputed from the
stored suffix moments for every match. Equality of the
full moments implies equality of the packed keys, and a
key collision alone cannot pass the exact moment check.

To limit the memory used at width 26, the sweep can
build entries for an inclusive range of left heights.
Every canonical word has one left height at the fixed
cutoff, so disjoint ranges partition both the count
and the candidate set. During recursion each further
color-two occurrence changes the height by one. At
most every other remaining position can have that
color, which gives a safe bound for reaching the range.
The temporary uncentered moment values fit in signed
sixteen-bit fields, since they have magnitude at most
\(13^4\). The runner records the range in its manifest.

Exact Laurent multiplication checks the first residue
condition against the diagonal derivative on 1,023 short
words and all four conditions against the full derivative
on the 291 whose square specializes to identity. On the
length-39 calibration shard, the earlier moments and
tests at one retained 79 words. The first residue test
retains 59 and the four together retain eight.
At width 22 the union of negative, zero, and positive
left-height ranges agrees with all four direct length-43
shards in both calibration fields, including the count
of every shard and the exact set of emitted candidates.
The archived length-51 prefix `0000001010110111001111110`
fixes the width-26 cutoff height to four. The single-height
index and direct recursion agree on 2,634,654 necklaces and
the same four words at \(t=1\) in each calibration field.
The six-byte implementation reproduced those counts and
survivors and the width-22 split calibration in both fields.
The first eight depth-seventeen shards at length 61,
restricted to cutoff heights \([-2,2]\), covered
10,838,009,345,605 canonical words. They emitted no
survivors at \(t=-2\) modulo 2147483647. This is
partial coverage of both the prefix and height ranges.
The six-byte pilot then covered \(74{,}407{,}088{,}158{,}959\)
canonical words for the first 32 depth-seventeen shards and
cutoff heights from minus five through five. None survived.
The complete length-61 necklace count is 6,300,117,511,512,825.
The two pilots overlap. The larger pilot counts are recorded
by prefix. [Length-61 pilot census](fold-odd-reflection-sweep/length61-central-pilot.tsv)


```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=24 "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/verify_sweep.py" /tmp/reflection-sweep --wide-index 24 --necklaces --moments --height-residue --indexed --parameter 2147483645 --prime 2147483647
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=26 "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep-26
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep-26 61 /tmp/reflection-length61 --prefix-depth 17 --left-height -2 2 --jobs 8 --limit 8 --parameter 2147483645 --prime 2147483647 --moments --indexed --shared-index
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep-26 61 /tmp/reflection-length61-central --prefix-depth 17 --left-height -5 5 --jobs 6 --limit 32 --parameter 2147483645 --prime 2147483647 --moments --indexed --shared-index
```
