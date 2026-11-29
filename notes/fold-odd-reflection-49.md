# Odd reflection words at cyclic length 49

The length-49 run partitioned the canonical binary turn necklaces
into 8,192 depth-thirteen prefix shards. The independent Burnside
count is 1,914,795,759,939. The filter uses \(t=-2\) in
\(\mathbb F_{2147483647}\). The exact Laurent trace and original Artin matrix replay rejected
all 960 modular survivors. The [compact shard table](fold-odd-reflection-sweep/length49.tsv)
records every nonzero count and all survivors.

## Field calibration

The template instantiates the same recursion and matrix products at
both primes. At length 35, the new instantiation gave byte-identical
output to a generic implementation at \(t=-2\). The complete check
counted 163,617,805 canonical words and rejected all 18 survivors by
exact Laurent and Artin replay. Both instantiations passed 224 exact
calibrations and the direct necklace comparison through length 13.
The resumable runner also passed a stop and resume test at length 13
with 16 depth-four prefixes and 105 canonical words.

## Suffix table

Once ten turns remain, a strict increase from the inherited bit
sets the necklace period to the current position, which is greater
than half the word length. All subsequent inherited bits after
that increase come from the fixed shard head. A completion with
an increase must therefore have its final increase at the closing
turn. A completion with no increase is accepted when the existing
period divides the length.

The optimized recursion uses the packed prefix and its period
to recover the sequence of inherited bits with no increase.
For each such sequence, the table lists the lexicographically
larger suffixes that satisfy the rules after their first increase.
It groups them by the number of ones. That number determines
both the closing residue and the weight bound. The program looks
up the product of the last nine reflection matrices in a second
table and takes a single trace of the whole word.

The two implementations matched every shard at length 21 with
depth ten and both field parameters. This compared 1,024
prefixes and 16,651 canonical words at each specialization.
They also matched selected depth-ten shards at length 35 and
16 actual length-49 shards.
On a length-39 shard the optimized prototype ran in 1.11 seconds
of CPU time compared with 6.66 seconds for the previous version.
The first 60 completed length-49 shards used the previous
implementation. The optimized program enumerated the remaining
prefixes with the same partition and specialization.

## Reproduction

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 49 /tmp/reflection-length49 --prefix-depth 13 --jobs 20 --parameter 2147483645 --prime 2147483647
python3 -B "$src/verify_sweep.py" /tmp/reflection-sweep --necklaces --prefix-depth 13 --parameter 2147483645 --prime 2147483647 /tmp/reflection-length49/necklace-*.txt
```

The verifier checked all 8,192 prefix labels, the Burnside total,
and each surviving modular trace independently. This is an exact
external computation at one cyclic length.
