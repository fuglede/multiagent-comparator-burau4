# Projective row collisions by signed exponent

The Lean theorem `signed_exponents_eq_of_sameProjectiveRow`
forces the two signed folding exponents to agree whenever two
Laurent last rows are projectively equal. The companion theorem
`sameProjectiveRow_iff_areaNormalizedRow_eq` turns this into
ordinary row equality after multiplying by the area monomial.
[Lean row normalization](../Proofs/RowAreaNormalization.lean)

Group the canonical peripheral coset representatives by those
two integers. A prefix can reach a given group only if the
Manhattan distance to its target exponents is at most the
remaining length. The traversal uses this inequality to skip
irrelevant branches. The projective test and the `Ba` and
`aBA` exclusions remain those of the original row search.
[Coset representatives and half-ball deduction](fold-projective-row.md)

The suffix recurrence counts all continuations of length at most
the remaining budget with given exponent difference and last
letter. It adds the empty suffix when both differences vanish
and prepends each letter allowed by free reduction. The first
three letters also use the two coset restrictions. Each group
stores an eight-byte record with a truncated fingerprint and a
group-local preorder index. The suffix recurrence reconstructs
the spelling of a matching record. Equal normalized rows must
give equal fingerprints. The second field tests ordinary
projective equality and the existing Laurent and Artin replay
handles any pair that survives.

| Half-radius | Representatives | Fingerprint pairs | Two-field pairs |
| ---: | ---: | ---: | ---: |
| 6, unpruned | 1,457 | 179 | 179 |
| 15 | 25,509,168 | 26 | 0 |
| 21 | 18,596,183,472 | 8,702,112 | 0 |
| 22 | 55,788,550,416 | 204,054,263 | 0 |

The radius-six run reproduced the same 179 pairs as the
existing disk partitioner. Exact normalization and the original
Artin check classified them as trivial peripheral collisions.
An independent integer recurrence matched every exponent group
at radii 21 and 22. The latter has 1,013 groups.
[Radius-22 group census](fold-row-exponent-radius22.txt)

At radius 22 the large exponent groups fit within the shared
six-gigabyte record budget by sorting their records in place.
The smaller groups retain the auxiliary radix buffer and
reserve both arrays against that budget. The new in-place
sort distributes records by their most significant byte
within each range, then sorts smaller ranges directly. This
keeps equal fingerprints together. Forcing the new sort
through its byte partitions reproduced the 179 exact
radius-six calibration pairs. The completed radius-22 run used
the earlier in-place comparison sort.

The exact bounded computation excludes all nonperipheral
projective row stabilizers through folding length 44. The
checked parity and peripheral-power criteria then exclude
nonidentity kernel words through folding length 45.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread notes/fold-row-area.cpp -o /tmp/burau-row
/tmp/burau-row 6 exponents 4 full > /tmp/burau-row-pairs-6.txt
python3 -B notes/fold-row-area.py /tmp/burau-row-pairs-6.txt --radius 6
/tmp/burau-row 21 exponents 6 > /tmp/burau-row-pairs-21.txt 2> /tmp/burau-row-counts-21.txt
python3 -B notes/fold-projective-row.py /tmp/burau-row-pairs-21.txt --expected 0
/tmp/burau-row 22 exponents 6 > /tmp/burau-row-pairs-22.txt 2> /tmp/burau-row-counts-22.txt
python3 -B notes/fold-row-area.py /tmp/burau-row-pairs-22.txt --radius 22 --census /tmp/burau-row-counts-22.txt
python3 -B notes/fold-projective-row.py /tmp/burau-row-pairs-22.txt --expected 0
```
