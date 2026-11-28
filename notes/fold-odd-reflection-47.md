# Odd reflection words at cyclic length 47

The depth-twelve prefix partition covered all 4,096 binary shards.
It produced 499,069,107,643 canonical words, matching the independent
Burnside count. The [shard table](fold-odd-reflection-sweep/length47.tsv)
records every nonzero count and all 544 modular survivors at
\(t=37\) in \(\mathbb F_{998244353}\). Every omitted prefix had
zero words.

The verifier checked each survivor's canonical prefix and modular
residue, then evaluated its Laurent trace and multiplied the original
Artin Burau matrices of its decoded square. Every word had a
nonidentity square over the integral Laurent ring.

## Endpoint optimization

In the binary necklace recursion the last turn must return the
color to zero. At the preceding position, color zero itself has
no allowed closing turn, color one must take bit one, and color
two must take bit zero. Test that single closing bit against the
period and weight constraints. The modular trace can then be
calculated directly from the partial matrix and the penultimate
reflection, using the diagonal entries of their product.

The optimized and original executables gave byte-identical output
at lengths 17, 25, 29 and 35, and on a depth-ten prefix at length
33. The standard verifier also calibrated 224 exact Laurent tests
and compared the necklace generation with direct enumeration
through length 13. [Earlier sweep and verifier](fold-odd-reflection-43.md)

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$src/reflection_sweep.cpp" -o /tmp/reflection-sweep
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-sweep 47 /tmp/reflection-length47 --prefix-depth 12 --jobs 14
python3 -B "$src/verify_sweep.py" /tmp/reflection-sweep --necklaces --prefix-depth 12 --parameter 37 /tmp/reflection-length47/necklace-*.txt
```

This is an exact external computation at cyclic length 47.
