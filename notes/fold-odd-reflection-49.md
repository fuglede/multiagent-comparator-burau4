# Odd reflection words at cyclic length 49

The length-49 run partitions the canonical binary turn necklaces
into 8,192 depth-thirteen prefix shards. The independent Burnside
count is 1,914,795,759,936. The filter uses \(t=-2\) in
\(\mathbb F_{2147483647}\). Each modular survivor requires a Laurent
trace replay and an original Artin square replay.

## Field calibration

The template instantiates the same recursion and matrix products at
both primes. At length 35, the new instantiation gave byte-identical
output to a generic implementation at \(t=-2\). The complete check
counted 163,617,805 canonical words and rejected all 18 survivors by
exact Laurent and Artin replay. Both instantiations passed 224 exact
calibrations and the direct necklace comparison through length 13.
The resumable runner also passed a stop and resume test at length 13
with 16 depth-four prefixes and 105 canonical words.

## Reproduction

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 49 /tmp/reflection-length49 --prefix-depth 13 --jobs 20 --parameter 2147483645 --prime 2147483647
python3 -B "$src/verify_sweep.py" /tmp/reflection-sweep --necklaces --prefix-depth 13 --parameter 2147483645 --prime 2147483647 /tmp/reflection-length49/necklace-*.txt
```

The length-49 enumeration is in progress.
