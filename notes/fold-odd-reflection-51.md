# Odd reflection words at cyclic length 51

The length-51 sweep used 16,384 depth-fourteen prefix shards.
Burnside's count is 7,358,822,923,111 canonical turn necklaces.
The filter requires both centered height moments to vanish and
trace one at \(t=-2\) in \(\mathbb F_{2147483647}\).
One word passed both the moment screen and the modular trace.
Exact Laurent trace and original Artin matrix replay rejected it.
The [compact shard table](fold-odd-reflection-sweep/length51.tsv)
records every nonzero count and the surviving word.

## Centered height screen

The odd word has form \(W r_0\).
The first and third centered height moments of \(W\) must
vanish if its half-turn square is a kernel word. The
[Lean proof and the signed formula](fold-half-turn-moments.md)
use the Heisenberg quotient and the derivative at \(t=-1\).
The optional screen retains the total number of canonical
necklaces and tests the finite-field trace only for words
with both moments zero.

The Python verifier compares the screen with a separate
signed-height computation on the decoded free word. Its tests
include the recursive and tabulated suffix paths in both
finite fields. Of the 960 length-49 modular survivors, 28
satisfied the first centered condition and zero satisfied both.
In a length-39 benchmark the screen preserved the word count
and reduced CPU time from 0.86 seconds to 0.37 seconds.

## Indexed suffix join

The indexed version uses the final sixteen turns as a suffix.
For each suffix it records the stable-height change, both
raw moment sums after centering, and the product of the last
fifteen reflection matrices. The starting color is fixed
by the number of ones and the required final color. For a
fixed prefix and a fixed suffix height change, the full
height is known. The two necessary equations then ask for
the suffix with centered moments equal to the negated
prefix moments. Searching these keys avoids evaluating all
suffix completions individually.

The index considers every suffix satisfying those equations.
It then verifies the regular necklace period and weight
conditions on each match. A separate integer recurrence counts
all canonical completions, including those excluded by the
moment conditions. Once a suffix increases the inherited bit,
its period is greater than half the word length. The only way
for that period to divide the completed length is to increase
at the final turn as well. Between increases, the inherited
bits come from the fixed head. Counting possible increases
by position and number of ones gives the total without
evaluating a field trace on the excluded suffixes.

The indexed and unindexed runs matched at length 31 for both
finite fields, including the complete accepted sets at \(t=1\).
They also matched the counts and accepted words on two
explicit length-51 shards. The run used the unindexed method for 190 completed shards and
the index for the remaining prefixes. The combined verification
checked the full prefix partition and the independent Burnside
total. This is an exact external computation.

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 51 /tmp/reflection-length51 --prefix-depth 14 --jobs 20 --parameter 2147483645 --prime 2147483647 --moments --indexed
python3 -B "$src/verify_sweep.py" /tmp/reflection-sweep --necklaces --prefix-depth 14 --parameter 2147483645 --prime 2147483647 --moments --indexed /tmp/reflection-length51/necklace-*.txt
```
