# Splitting large projective row groups by signed grid sums

A projective collision of last rows for folding words \(u,v\)
forces equality of the signed exponents. It also forces equality
of two additional signed sums along their grid paths,
\[
J_x=\sum\tbinom{x}{2}\,dy,\qquad
J_y=\sum\tbinom{y+1}{2}\,dx.
\]
Here \(x\) is constant on each signed vertical step \(dy\), and
\(y\) is constant on each signed horizontal step \(dx\).
The formulas apply to negative coordinates as integer polynomials.

## Recovering the sums from a projective stabilizer

Write \(w=uv^{-1}\). Equal projective rows imply that the
original last row of \(W(w)\) is a scalar multiple of \(e_3^T\).
The exponents of \(w\) are zero by the checked exponent equality.
The grid path for \(w\) follows \(u\) and then \(v\) backward
from their common endpoint, so its sums are the differences
of the respective sums for \(u,v\). Removing a free cancellation
does not change either sum.
[Projective row criterion](fold-projective-row.md)

In the normalized frame, the original last row is \((0,t,t)\).
After scaling by \(t^{-1}\), write \(r_0=(0,1,1)\).
The first coordinate of \(r_0 W(w)\) in that frame is identically
zero for a projective stabilizer. Factor \(w\) into pivots
\(B^h A^m B^{-h}\) at the signed horizontal heights. At \(t=-1\),
\(A=I\), so each pivot is the identity and its derivative is
\(m B(-1)^h \operatorname{diag}(1,-1,0) B(-1)^{-h}\).
Derivative contributions from the two \(B\)-powers cancel.
The row \(r_0 B(-1)^h\) is \((h,1+h,1+2h)\).
The first column of \(B(-1)^{-h}\) is
\((1-h^2,-2h-h^2,h^2+h)^{\mathsf T}\).
Consequently the first derivative coordinate at this pivot is
\[
mh(1-h^2)+m(1+h)(2h+h^2)=3m h(h+1).
\]
Summation gives \(6J_y(w)\), which must vanish.
[Normalized frame](../Proofs/NormalizedReflectionFrame.lean)

Conjugation by \(\sigma_2\sigma_1^2\) preserves the matrix
centralizer of the three-strand disk twist
\(D=(\sigma_2\sigma_1)^3\), since both \(\sigma_1\) and
\(\sigma_2\) commute with \(D\). The projective stabilizer is
that centralizer in the folding group. The conjugation sends
\(a\mapsto b,\ b\mapsto b^{-1}a^{-1}b\).
This follows by composing the two \(\sigma_1\)-shears
\(b\mapsto a^{-1}b\) with the \(\sigma_2\)-change
\(a\mapsto b,\ b\mapsto b a^{-1}b\).
On a closed grid path the resulting word is the rotation
\(a\mapsto b,\ b\mapsto a^{-1}\) conjugated by \(b^{-1}\).
It sends a vertical step at \(x\) to a horizontal step of
opposite sign at height \(x-1\). Therefore its \(J_y\) is
\(-J_x(w)\), giving the second equality.

## Indexed search

If an exponent group exceeds the record budget, partition it
by \((J_x,J_y)\) modulo four. Each next-letter increment is
determined by the current exponents and the signed letter.
A forward count measures all sixteen group sizes. A backward
table for the chosen exponents counts all suffixes in each
moment residue at a given position and remaining length.
The backwards count gives both a safe traversal prune and
the group-local preorder decoding. The two counts must agree
before a refined group is checked. The original two-field
comparison then handles that entire group. The record budget
uses the largest actual storage requirement across its subgroups.

The exact replay verifies the four signed generator conjugations,
the two grid identities, and 512 original Artin derivatives.
For a closed word the first coordinate of the original last-row
derivative is \(-6J_y\), because the change of frame multiplies
that coordinate by \(t^{-1}\) and \(t=-1\).
Forcing the native code to split all exponent groups reproduces
the 179 exact unpruned calibration pairs at radius six. At
radius ten it checks all 104,976 canonical rows in all 221
exponent groups without finding a pair.

The independent forward count predicts 167,365,651,248 canonical
rows in 1,105 exponent groups at radius 23. The largest unrefined
group contains 1,648,390,867 rows. The production run refines those
groups whose direct record storage would exceed the budget.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DFOLD_ROW_MOMENT_THRESHOLD=0 notes/fold-row-area.cpp -o /tmp/burau-row-moment-test
/tmp/burau-row-moment-test 6 moments 4 full > /tmp/burau-row-moment-pairs-6.txt
python3 -B notes/fold-row-area.py /tmp/burau-row-moment-pairs-6.txt --radius 6
python3 -B notes/fold-row-cubic-buckets.py
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread notes/fold-row-area.cpp -o /tmp/burau-row-moment
/tmp/burau-row-moment 23 moments 8 > /tmp/burau-row-moment-pairs-23.txt 2> /tmp/burau-row-moment-counts-23.txt
~~~

The moment separation is a paper argument. The derivative
and enumeration checks are exact computations.
