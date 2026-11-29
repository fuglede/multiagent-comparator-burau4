# Odd reflection words at cyclic length 53

The length-53 run uses 32,768 depth-fifteen prefix shards.
The independent Burnside count is 28,324,525,958,305.
The screen requires both centered height moments to vanish and
trace one at \(t=-2\) in \(\mathbb F_{2147483647}\).
The indexed suffix join uses eighteen turns in this run.
The enumeration and exact replay are in progress.

The wider index matched complete length-35 recursions in both
fields, including the accepted sets at \(t=1\). The arithmetic
verification also matched the short exact checks and the
independent height-moment replay. The coverage recurrence and
the suffix joins use the same rules as the length-51 sweep.
[Indexed join and replay](fold-odd-reflection-51.md)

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
