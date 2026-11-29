# Length 59 with signed linear-moment offsets

Use the cyclic turn quotient, centered linear and cubic
height tests, and the signed count and area at \(t=1\)
from the [length-57 sweep](fold-odd-reflection-57.md).
The length-59 Burnside count is 1,628,420,204,246,959.

Within a fixed suffix-height bucket the packed keys are
ordered by the signed linear moment, encoded as its
nonnegative value after adding a fixed bias. The higher
bits of each record therefore select a contiguous range
for each linear moment. The other key fields and the
suffix-code bits occupy the same positions. The search
uses only the selected range for its cubic and pair-count
lookup. Missing linear values have empty ranges.

Exact direct-recursion calibration agrees on four
length-43 shards at width 22 and four length-47 shards
at width 24, for \(t=1\) modulo 998244353 and \(t=-2\)
modulo 2147483647. These checks match each whole shard
count and each emitted word. The first 16 production
shards at width 24 covered 11,342,151,511,543 words
with no modular survivors. The complete run uses the
same manifest and extends that pilot.

The completed counts match all 1,628,420,204,246,959 canonical
length-59 words. The archive contains the 13,233 nonempty
prefix shards. They already exhaust the independent Burnside
count, so every omitted prefix is empty. The verification
checked the depth-seventeen prefixes, the binary hash from the
run manifest, and the centered moment and signed area conditions
of all twenty candidates. All twenty had nonconstant integral
traces and nonidentity squares in the original Artin matrices.
[Complete nonempty shard counts and survivors](fold-odd-reflection-sweep/length59.tsv)

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=24 "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/verify_sweep.py" /tmp/reflection-sweep --wide-index 24 --necklaces --moments --indexed --parameter 2147483645 --prime 2147483647
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 59 /tmp/reflection-length59 --prefix-depth 17 --jobs 16 --parameter 2147483645 --prime 2147483647 --moments --indexed --shared-index
```
