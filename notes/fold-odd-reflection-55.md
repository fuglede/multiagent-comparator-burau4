# Odd reflection words at cyclic length 55

The length-55 run completed all 65,536 depth-sixteen
shards and matched the independent count of
109,178,172,784,765 canonical necklaces. It uses the two centered height moments
and trace one at \(t=-2\) in \(\mathbb F_{2147483647}\).
Fifty words survived. All had nonconstant integral Laurent
traces with 28 to 53 terms and nonidentity squares under
independent original Artin multiplication.
[Nonempty shards and survivors](fold-odd-reflection-sweep/length55.tsv)
A dash in the candidate column marks an empty survivor list.

The suffix index covers the last twenty turns. Independent
prefix workers share one read-only index. Their outputs carry
a prefix header and are saved as individual shard records
after validation. A resumed run reads only its incomplete
prefixes and checks the executable and field manifest.

At length 39, a shared-index run completed four shards before
resuming to complete twelve more. The sixteen shard counts and
60,263 accepted words at \(t=1\) matched the direct recursion.
The indexed implementation also passed the two-field length-39
comparison and the standard short-word arithmetic calibrations.

The wider index uses the 64-bit repeated-suffix count fix from
length 53. The independent count repair adjusted 235 previously
completed shards by a combined decrease of 120,551,699, giving
18,032,675,273,895 canonical words and ten field survivors at
the restart. The repaired shard set keeps its original candidate
records. Subsequent shards use the fixed executable.
[Count discrepancy and repair](fold-odd-reflection-53.md)

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=20 "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 55 /tmp/reflection-length55 --prefix-depth 16 --jobs 20 --parameter 2147483645 --prime 2147483647 --moments --indexed --shared-index
```

Run the verifier on all 65,536 shard paths with prefix depth 16,
field parameter 2147483645, prime 2147483647, and the moment and
indexed checks enabled. Expand the paths within Python as in the
[length-53 reproduction](fold-odd-reflection-53.md).
