# A fourth-root key for the indexed reflection search

At \(t=i\), every normalized reflection has Gaussian affine form
\(G=(Q,v)\) with a monomial two-by-two top block \(Q\) and bottom
row \((1-i)v\). The last diagonal entry is one. Products obey
\((Q,v)(R,w)=(QR,vR+w)\). An integral involution must satisfy
\(Q^2=I\) and \(v(Q+I)=0\).

For an odd word write its top block as
\(Q=(-1)^F A^X B^Y S_0\), where
\(A=\operatorname{diag}(i,-i)\), \(B=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\),
and the centered linear condition is \(2F=XY\).
Moving the powers of \(B\) across powers of \(A\) gives the factor
\((-1)^F\) since \(BA=-AB\). The relation also covers negative
exponents. The first moment equation forces \(X\) even when \(Y\)
is odd. In this case \(Q=B^Y S_0\), so its positive coordinate is
one at \(Y=1\bmod 4\) and zero at \(Y=3\bmod 4\), using zero-based
indices.

When \(Y\) is even, the matrix is
\(\left(\begin{smallmatrix}0&g\\\bar g&0\end{smallmatrix}\right)\)
with unit \(g\equiv1\pmod2\) for even \(X\) and \(g\equiv i\pmod2\)
for odd \(X\). This follows from \(B^2=-I\) and the diagonal form
of \(A\). The indexed odd-color parity determines the required
parity of \(X\).

Split the product into affine halves. The total bottom row has
\(v=v_LQ_R+v_R=v_LQ_L^{-1}Q+v_R\). Taking its projection to
the positive eigenline of \(Q\) thus gives contributions from
\(v_LQ_L^{-1}\) and \(v_R\) separately. For the even-height case
the projection can use \(v_0+\bar g v_1\). Each half supplies a
two-bit signature for the relevant projection modulo two, using
the residue of the real and imaginary coefficients. The signs
agree because negation fixes this residue. Every passing packed
match still takes the full affine square over the Gaussian
integers before its finite-field trace evaluation.

Each suffix record omits its closing turn. Given the starting
color of its bucket and the other turns, the last color must
be one or two, and exactly one turn returns it to zero. The
two-bit signature and the shorter code fit in the existing
six-byte record by truncating one further cubic bit. The full
cubic value is checked after every matching lookup.

## Exact calibration

Direct matrix multiplication after Gaussian specialization checks
the native candidate sets. The width-22 run matches direct recursion
and all three disjoint height ranges on four length-43 shards in
each field. These four shards represent 1,620,637 words and have
eight earlier candidates per field, all removed by the new test.
A further length-43 calibration includes ten candidates that pass
the exact fourth-root test and verifies that the indexed join
retains all ten.

At width 28 the cutoff-height-zero shard
`000001000101110111010011110` at cyclic length 55 has 14,119,758
words in each field. At the calibration value \(t=1\) 176 words
pass the earlier indexed screens and exact specialization retains
84, all of which the Gaussian join emits.

At length 61 and cutoff height one, the first 128 depth-17
shards contain 31,942,967,893,632 words and give zero
survivors at \(t=-2\) modulo 2147483647. This cutoff height is
disjoint from the width-28 height-zero pilot on the same
prefixes. The shard archive records the coverage of the
height-one run. The same 128 prefixes at cutoff height minus one
contain 32,676,040,802,883 words and also give zero survivors.
Heights two and minus two on those prefixes contain
29,024,591,747,370 and 30,403,916,566,360 words, respectively.
Both give zero survivors. The five disjoint height slices
cover 157,290,678,475,481 words altogether.
[Height-one counts](fold-odd-reflection-sweep/length61-height-one-gaussian28.tsv)
[Height-minus-one counts](fold-odd-reflection-sweep/length61-height-negative-one-gaussian28.tsv)
[Height-two counts](fold-odd-reflection-sweep/length61-height-two-gaussian28.tsv)
[Height-minus-two counts](fold-odd-reflection-sweep/length61-height-negative-two-gaussian28.tsv)

The baseline width-28 height-zero run continued on the next 512
prefixes with the same parameter and prime. These prefixes contain
102,888,917,660,440 additional words and no survivors. The 640
height-zero prefixes contain 136,132,079,125,676 words. With the
other four height slices the disjoint coverage is
260,179,596,135,921 words.
[Height-zero extension](fold-odd-reflection-sweep/length61-height-zero-width28-extension.tsv)

The first 128 prefixes at cutoff heights three and minus three
add 24,803,128,055,012 and 26,691,926,122,649 words. The first
slice gives zero field hits. The second gives one field hit,
whose integral trace has coefficient \(-1\) at \(t^{-29}\).
The direct original matrix multiplication also rejects it.
The seven disjoint slices now cover 311,674,650,313,582 words.
[Height-three counts](fold-odd-reflection-sweep/length61-height-three-gaussian28.tsv)
[Height-minus-three counts](fold-odd-reflection-sweep/length61-height-negative-three-gaussian28.tsv)

```sh
src=notes/fold-odd-reflection-sweep
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=22 "$src/reflection_sweep.cpp" -o /tmp/reflection-baseline22
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=22 -DREFLECTION_GAUSSIAN_JOIN=1 "$src/reflection_sweep.cpp" -o /tmp/reflection-gaussian22
python3 -B notes/fold-reflection-gaussian-join.py /tmp/reflection-baseline22 /tmp/reflection-gaussian22
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=28 "$src/reflection_sweep.cpp" -o /tmp/reflection-baseline28
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread -DREFLECTION_INDEX_DEPTH=28 -DREFLECTION_GAUSSIAN_JOIN=1 "$src/reflection_sweep.cpp" -o /tmp/reflection-gaussian28
python3 -B notes/fold-reflection-gaussian-join.py /tmp/reflection-baseline28 /tmp/reflection-gaussian28 --width 28
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-gaussian28 61 /tmp/reflection-61-gaussian1 \
  --indexed --moments --shared-index --jobs 6 --prefix-depth 17 --limit 128 \
  --left-height 1 1 --parameter 2147483645 --prime 2147483647
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-gaussian28 61 /tmp/reflection-61-gaussian-negative-one \
  --indexed --moments --shared-index --jobs 6 --prefix-depth 17 --limit 128 \
  --left-height -1 -1 --parameter 2147483645 --prime 2147483647
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-gaussian28 61 /tmp/reflection-61-gaussian2 \
  --indexed --moments --shared-index --jobs 6 --prefix-depth 17 --limit 128 \
  --left-height 2 2 --parameter 2147483645 --prime 2147483647
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-gaussian28 61 /tmp/reflection-61-gaussian-negative-two \
  --indexed --moments --shared-index --jobs 6 --prefix-depth 17 --limit 128 \
  --left-height -2 -2 --parameter 2147483645 --prime 2147483647
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-baseline28 61 /tmp/reflection-61-base0 \
  --indexed --moments --shared-index --jobs 6 --prefix-depth 17 --limit 640 \
  --left-height 0 0 --parameter 2147483645 --prime 2147483647
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-gaussian28 61 /tmp/reflection-61-gaussian3 \
  --indexed --moments --shared-index --jobs 6 --prefix-depth 17 --limit 128 \
  --left-height 3 3 --parameter 2147483645 --prime 2147483647
python3 -B "$src/run_necklace_batches.py" /tmp/reflection-gaussian28 61 /tmp/reflection-61-gaussian-negative-three \
  --indexed --moments --shared-index --jobs 6 --prefix-depth 17 --limit 128 \
  --left-height -3 -3 --parameter 2147483645 --prime 2147483647
```

The join condition is a paper deduction checked against exact
Gaussian matrices. The related affine specialization is formalized
in the `fold-reflection-fourth-root` proposal.
