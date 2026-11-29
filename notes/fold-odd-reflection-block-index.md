# A two-block suffix index for the reflection sweep

The indexed join keeps its six-byte sorted record, including
the suffix code and truncated key. It reconstructs each code's
suffix data from two much smaller tables. A width of 28 can
therefore be indexed at a fixed cutoff height without allocating
one full modular matrix and moment tuple per suffix code.

For a suffix of even turn width \(W\), the last turn closes at
color zero and does not multiply a reflection matrix. The other
\(W-1\) turns are split into two blocks, with the first block
having even length. Thus both start with the same sign convention
as the original suffix. The initial color of a complete suffix is
\(-(W+\operatorname{popcount}(\mathrm{code}))\bmod3\), because
the two turn types add one and two modulo three.
This agrees with the color at which each record is indexed.
[The earlier index](fold-odd-reflection-61.md)

A table entry contains the raw height moments, signed count and
area, sixth-root residue sums, and finite-field product for one
short block at a given start color. The second table lookup uses
the actual end color of the first block. The joined linear moment
adds the shift of the second block by the first height. For the
centered cubic, evaluate the two precomputed cubic polynomials
at arguments differing by twice that height. The signed pair sums
use the sign of the first block, and the signed area includes
the cross product of its two projected totals with those in the
second block.

The packed join first checks the full cubic and the full indexed
residue. A matching suffix then uses the full signed areas and
the other three residue checks, translating each linear label by
its value at the block boundary. The modular trace test composes
the stored short products only for a matching suffix. Equality of
the complete join invariants still implies equality of the packed
keys. The memory for the tables depends on the larger block length,
while the records continue to scale with the full suffix width.

## Calibration

The width-22 implementation agreed with direct recursion on all
four published length-43 shards, in both calibration fields.
Their counts and survivor sets also agreed after splitting the
cutoff height range. The independent replay checks the height,
unit, and sixth-root conditions on the original Artin matrices.

At width 28, prefix `000001000101110111010011110` at cyclic
length 55 fixes the cutoff height to zero. The two-block index
and direct recursion both counted 14,119,758 words in this shard.
They emitted the same 176 survivors at \(t=1\) modulo 998244353
and no survivors at \(t=-2\) modulo 2147483647. The largest
measured resident set was approximately 2.3 GiB.
The length-61 fixed-height-zero pilot completed all 128 selected
depth-17 shards. They covered 33,243,161,465,236 canonical words
at that cutoff height and emitted no modular candidates at \(t=-2\)
modulo 2147483647. The selected prefixes are the first 128
17-bit strings in lexicographic order.
[Per-shard counts](fold-odd-reflection-sweep/length61-height-zero-width28.tsv)

~~~sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=22 "$src/reflection_sweep.cpp" -o /tmp/reflection-block22
python3 -B "$src/verify_sweep.py" /tmp/reflection-block22 --wide-index 22 --height-split --indexed --moments --height-residue --necklaces --parameter 2147483645 --prime 2147483647
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=28 "$src/reflection_sweep.cpp" -o /tmp/reflection-block28
/tmp/reflection-block28 1 55 --necklaces 000001000101110111010011110 --moments
/tmp/reflection-block28 1 55 --necklaces 000001000101110111010011110 --left-height 0 0 --moments --indexed
/tmp/reflection-block28 2147483645 55 --necklaces 000001000101110111010011110 --prime31 --moments
/tmp/reflection-block28 2147483645 55 --necklaces 000001000101110111010011110 --left-height 0 0 --prime31 --moments --indexed
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-block28 61 /tmp/reflection-61-height0 --prefix-depth 17 --left-height 0 0 --jobs 4 --limit 128 --parameter 2147483645 --prime 2147483647 --moments --indexed --shared-index
~~~
