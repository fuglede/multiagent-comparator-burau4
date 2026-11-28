# Exact odd-reflection sweep

Let \(F=\langle a,b\rangle\) be the free group on the folding braids,
and let \(\iota\) invert both generators while preserving multiplication
order. Form the semidirect product \(F\rtimes\langle r_0\rangle\), where
\(r_0^2=1\) and \(r_0wr_0=\iota(w)\). Set \(r_1=ar_0\) and \(r_2=r_0b\).
They are involutions, and
\[
F\rtimes\langle r_0\rangle
=\langle r_0,r_1,r_2\mid r_0^2=r_1^2=r_2^2=1\rangle .
\]
Indeed \(a=r_1r_0\) and \(b=r_0r_2\) recover the semidirect product
generators and conjugation relations. A cyclically reduced odd word
of length at least three has a freely reduced square in the even
subgroup \(F\). Every odd word is uniquely \(wr_0\), and its square is
\(w\iota(w)\).

The sweep excludes integral Burau kernel squares of cyclically
reduced odd reflection words of lengths 3 through 41. Conjugating
an odd word to shorten it preserves this test.

## Integral trace screen

Use the frame \(D=(e_1,t e_3,(1,1+t,t)^{\mathsf T})\).
Over the Laurent fraction field, conjugation by \(D\) gives
\[
\widehat A=\operatorname{diag}(-t^{-1},-t,1),\qquad
\widehat B=SE,\qquad
S=\begin{pmatrix}0&1&0\\1&0&0\\0&0&1\end{pmatrix},\qquad
E=\begin{pmatrix}1&0&0\\0&s-1&s(1-t^{-1})\\0&1-t&1-s\end{pmatrix},
\]
where \(s=t+t^{-1}\). The frame identities follow by multiplying
the checked folding matrices by \(D\) and comparing entries.
The reflection generators act by \(S,\widehat A S,E\).
The identity \((s-1)^2+s(1-t)(1-t^{-1})=1\) verifies the involution
relations. Each reflection has determinant \(-1\) and fixes
\((1,1,-1)^{\mathsf T}\) at \(t=-1\).

An odd product with square equal to the identity has eigenvalues
in \(\{1,-1\}\) over \(\mathbb Q(t)\) and determinant \(-1\).
The fixed vector at \(-1\) rules out the matrix \(-I\).
Thus it has exactly one negative eigenvalue and trace one.
In particular, every odd word whose square is a Laurent kernel
word has trace one at \(t=37\) in \(\mathbb F_{998244353}\).

The sweep multiplies the three reflection matrices in this finite
field. For each survivor the verifier computes the exact Laurent
trace, expands the squared word into Artin generators, and computes
the Laurent matrix of that expansion. It checks free nontriviality
by reduction in \(F\). The two Laurent tests use the arithmetic in
`notes/modular-witnesses.py`.

## Coverage

Cyclic rotation preserves trace. An odd cyclically reduced word
of length at least three contains all three letters, since a
cyclically reduced word on two involutions alternates and has
even length. In the direct replay it therefore suffices to start
with \(r_0\). There are \((2^n-2)/3\) length-\(n\) choices for
odd \(n\), from the recurrence for two choices at each step
and the final restriction to an ending different from \(r_0\).

The longer replay also uses global permutations of the reflection
colors. On the even subgroup the transposition \((0\,1)\) sends
\((a,b)\) to \((a^{-1},ab)\), and \((1\,2)\) sends them to
\((b^{-1},a^{-1})\). Both are compositions of the elementary
changes in `Burau4.Nielsen.reword_ker`. Thus these permutations
preserve the integral kernel test on the square.

Encode a cyclic color word by \(n\) binary turns including
the last step back to the first color. Turn zero adds 1 modulo 3
and turn one subtracts 1. With \(k\) ones, closure is
\(n-2k\equiv0\pmod3\). Cyclic rotation rotates the turns. Global
color permutations allow any starting color and can complement
the turn sequence. Since \(n\) is odd, keep
\(k\le\lfloor n/2\rfloor\) and start with color zero.
The replay enumerates the lexicographically least rotation of
each such sequence using the standard recursion, with early
pruning if the number of ones exceeds the bound.
[Sawada, Figure 2.1](https://www.cis.uoguelph.ca/~sawada/papers/brace.pdf)

The verifier independently checks coverage by Burnside's lemma.
For fixed \(k\), a rotation with \(n/d\) orbits of size \(d\)
fixes \(\binom{n/d}{k/d}\) binary words when \(d\mid k\).
There are \(\varphi(d)\) such rotations for each \(d\mid n\).
Dividing the sum by \(n\) and summing over the retained \(k\)
gives the expected counts.

## Results

The direct replay screened 3,817,748,696 odd words at lengths
3 through 33 with initial color zero. None had modular trace one.

| Length | Canonical turn sequences |
| ---: | ---: |
| 35 | 163,617,805 |
| 37 | 619,094,385 |
| 39 | 2,349,384,031 |
| 41 | 8,939,118,925 |

These 12,071,215,146 canonical turn sequences yielded 22 modular
survivors. Both exact Laurent checks rejected every survivor.
Calibration compared 224 exact traces and original Artin matrices
through length nine, with modular candidate-set agreement at four
field values. Brute binary enumeration checked the necklace replay
through length 13. The Nielsen kernel invariance is Lean-verified.
The finite sweep and Laurent replays are external exact arithmetic.

## Replay

Run from the repository root. Set `REFLECTION_JOBS` to the desired
number of parallel processes.

```sh
set -eu
notes=notes/fold-odd-reflection-sweep
export REFLECTION_RUN_DIR="$(mktemp -d /tmp/burau-reflection-sweep.XXXXXX)"
export REFLECTION_SWEEP="$REFLECTION_RUN_DIR/sweep"
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
    "$notes/reflection_sweep.cpp" -o "$REFLECTION_SWEEP"

"$REFLECTION_SWEEP" 37 3 > "$REFLECTION_RUN_DIR/direct-0"
printf '%s\n' 0101 0102 0120 0121 0201 0202 0210 0212 |
    xargs -P "${REFLECTION_JOBS:-8}" -n 1 sh -c \
        '"$REFLECTION_SWEEP" 37 33 "$1" > "$REFLECTION_RUN_DIR/direct-$1"' sh
python3 "$notes/verify_sweep.py" "$REFLECTION_SWEEP" "$REFLECTION_RUN_DIR"/direct-*

python3 - <<'PY' > "$REFLECTION_RUN_DIR/jobs"
from itertools import product
for length in (35, 37, 39, 41):
    for prefix in product("01", repeat=10):
        print(length, "".join(prefix))
PY
xargs -P "${REFLECTION_JOBS:-8}" -n 2 sh -c \
    '"$REFLECTION_SWEEP" 37 "$1" --necklaces "$2" > "$REFLECTION_RUN_DIR/necklace-$1-$2"' \
    sh < "$REFLECTION_RUN_DIR/jobs"
python3 "$notes/verify_sweep.py" --necklaces "$REFLECTION_SWEEP" "$REFLECTION_RUN_DIR"/necklace-*
```
