# Odd reflection words at cyclic length 53

The length-53 run completed all 32,768 depth-fifteen prefix
shards and matched the independent Burnside count of
28,324,525,958,305 canonical turn sequences.
The screen requires both centered height moments to vanish and
trace one at \(t=-2\) in \(\mathbb F_{2147483647}\).
The indexed suffix join uses eighteen turns in this run.
Seven words survived the field screen. Every survivor had a
nonconstant integral Laurent trace with 40 to 48 terms and a
nonidentity square on independent original Artin replay.
[Nonempty shards and survivors](fold-odd-reflection-sweep/length53.tsv)
A dash in the candidate column marks an empty survivor list.

The wider index matched complete length-35 recursions in both
fields, including the accepted sets at \(t=1\). The arithmetic
verification also matched the short exact checks and the
independent height-moment replay. The coverage recurrence and
the suffix joins use the same rules as the length-51 sweep.
[Indexed join and replay](fold-odd-reflection-51.md)

The first run exposed a count discrepancy of 250,957. The
indexed counting routine used a 32-bit temporary for two
periods of seventeen bits. Candidate selection used a separate
64-bit canonical comparison. The source now widens both
repeated-suffix buffers. The repair script independently
enumerates affected prefixes and counts completions with and
without the discarded bits. It corrected 231 shard totals by
a combined decrease of 250,957 and preserved every candidate
record. Four affected shards also gave identical complete
outputs under the fixed indexed and unindexed recursions.
The remaining prefix shards were run with the fixed buffer.
[Count repair](fold-odd-reflection-sweep/repair_index_counts.py)

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -DREFLECTION_INDEX_DEPTH=18 "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 53 /tmp/reflection-length53 --prefix-depth 15 --jobs 20 --parameter 2147483645 --prime 2147483647 --moments --indexed
```

To verify many logs without the operating system command-line
length limit, run the verifier with the paths expanded inside
Python.

```sh
python3 -B - <<'PY'
from pathlib import Path
from runpy import run_path
import sys
script = "notes/fold-odd-reflection-sweep/verify_sweep.py"
files = sorted(Path("/tmp/reflection-length53").glob("necklace-*.txt"))
sys.argv = [script, "/tmp/reflection-sweep", "--necklaces", "--prefix-depth", "15",
            "--parameter", "2147483645", "--prime", "2147483647", "--moments", "--indexed",
            *(str(path) for path in files)]
run_path(script, run_name="__main__")
PY
```
