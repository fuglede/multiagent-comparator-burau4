# Odd reflection words at cyclic length 43

The [odd reflection sweep](fold-odd-reflection-sweep.md) reduces an
odd cyclically reduced reflection word, up to rotation and color
permutation, to a binary necklace of turns. A nontrivial integral
kernel square would have trace one after specialization to
(\mathbb F_{998244353}) at (t=37).

The depth-ten prefix split covered all 1,024 shards. The 136 shards
with nonzero counts produced 34,093,383,807 canonical words, in
agreement with the independent Burnside count. The
[shard table](fold-odd-reflection-sweep/length43.tsv) gives every
nonzero count and the corresponding modular survivors. Unlisted
prefixes had zero words.

All 36 survivors had trace one at the chosen specialization. For
each survivor the verifier reconstructed its canonical prefix and
checked the exact Laurent trace. It also decoded the reflection
square into a nonempty free word, expanded the word in the original
Artin generators, and multiplied those Burau matrices over
(\mathbb Z[t,t^{-1}]). Every Laurent trace differed from one and
every square had a nonidentity Artin Burau matrix.

## Reproduce

Run from the repository root. The output directory must be empty on
its first use. Repeating the runner resumes unfinished prefix shards.

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 43 /tmp/reflection-length43 --jobs 8
python3 -B "$src/verify_sweep.py" /tmp/reflection-sweep --necklaces --prefix-depth 10 --parameter 37 /tmp/reflection-length43/necklace-*.txt
```

The verifier also compares 224 exact trace and Artin matrix tests with
the modular sieve at four values and compares the binary necklace
generator with direct enumeration through length 13. A separate
length-nine run interrupted after three prefixes tested resumption,
including recovery of an empty shard and a no-op rerun after all
prefixes completed.

This is an exact external computation at one cyclic length. A kernel
element need not arise as an odd reflection square.
