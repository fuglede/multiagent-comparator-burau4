# Exact odd-reflection sweep

Use the free group (F=langle a,b
angle) on the folding braids and
let (iota) invert both generators while preserving the order of
multiplication. Form the semidirect product (F
timeslangle r_0
angle)
where (r_0^2=1) and (r_0wr_0=iota(w)). Set
(r_1=ar_0) and (r_2=r_0b). These are involutions, and
[
F
timeslangle r_0
angle
=langle r_0,r_1,r_2mid r_0^2=r_1^2=r_2^2=1
angle.
]
Indeed (a=r_1r_0) and (b=r_0r_2) recover the generators of the
semidirect product and its defining conjugation equations. A
cyclically reduced odd word of length at least three in (r_0,r_1,r_2)
has a freely reduced square in the even subgroup (F). Every odd
word is uniquely (wr_0), and its square is (wiota(w)).

This sweep excludes integral Burau kernel squares for all cyclically
reduced odd reflection words of lengths 3 through 41. Conjugating an
odd word to shorten it preserves the test, since the entire
semidirect product has the reflection representation described below.
The bound is on the odd reflection word itself.

## Integral trace screen

Use (D=(e_1,t e_3,(1,1+t,t)^{mathsf T})).
Over the Laurent fraction field, conjugation by (D) gives
the folding matrices
[
widehat A=operatorname{diag}(-t^{-1},-t,1),qquad
widehat B=SE,qquad
S=egin{pmatrix}0&1&0\1&0&0\0&0&1end{pmatrix},qquad
E=egin{pmatrix}1&0&0\0&s-1&s(1-t^{-1})\0&1-t&1-send{pmatrix},
]
where (s=t+t^{-1}).
These formulas follow from the checked folding matrices by multiplying
by (D) and comparing entries. The reflection generators act as
(S,widehat A S,E). The identity
((s-1)^2+s(1-t)(1-t^{-1})=1) verifies their involution
relations and their determinants are (-1).
Each fixes ((1,1,-1)^{mathsf T}) at (t=-1).
An odd product with square equal to the identity has eigenvalues
in ({1,-1}) over (mathbb Q(t)). Its determinant is (-1),
and the fixed vector at (-1) rules out the matrix (-I).
It therefore has exactly one negative eigenvalue and trace one.
Consequently every odd word whose square is a kernel word has trace
one in (mathbb F_{998244353}) at (t=37).

The sweep multiplies matrices of the three reflections directly in
this finite field. A modular trace-one candidate receives two exact
checks using the Laurent arithmetic from `notes/modular-witnesses.py`.
The verifier computes its Laurent trace and, independently, expands
its square into the original Artin generators and checks the original
Burau matrix. Free reduction in (F) certifies that the squared word
is nontrivial.

## Coverage

For the direct replay, cyclic rotation preserves the trace. An odd
cyclically reduced word of length at least three contains all three
letters, since a cyclically reduced word on only two involutions
alternates and has even length. Thus it suffices to start with (r_0).
The number of words of a given odd length (n) then equals
((2^n-2)/3). This follows from the recurrence that each step has
two choices and the word must end away from (r_0).

For the longer replay, a global permutation of reflection colors
preserves the integral kernel test on the square. On the even
subgroup the transposition ((0,1)) sends
((a,b)) to ((a^{-1},ab)). The transposition ((1,2)) sends
((a,b)) to ((b^{-1},a^{-1})). Both are compositions of the
elementary changes in `Burau4.Nielsen.reword_ker`.
Therefore the squared word of every globally permuted odd word
belongs to the integral kernel exactly when the original square does.

Encode a cyclic color word by (n) binary turns, including its final
turn back to the starting color. Turn zero adds 1 modulo 3 and turn
one subtracts 1. With (k) ones, closure requires
(n-2kequiv0pmod 3). Cyclic rotation rotates the turn sequence.
Color permutations allow any starting color and can complement the
turn sequence. Since (n) is odd, keep only (klelfloor n/2
floor)
and start with color zero. The replay enumerates the lexicographically
least rotation of each retained turn sequence. It applies the standard
recursive necklace algorithm, with early pruning when the number of
ones already exceeds the bound. [Sawada, Figure 2.1](https://www.cis.uoguelph.ca/~sawada/papers/brace.pdf)

The verifier independently checks total coverage using Burnside.
For fixed (k), a rotation with (n/d) orbits of size (d) fixes
(inom{n/d}{k/d}) binary words when (dmid k). There are
(arphi(d)) such rotations for each (dmid n). Dividing their sum
by (n) and summing over the retained (k) gives the expected count.

## Results

The direct replay covered 3,817,748,694 words at odd lengths 5 through
33 with initial color zero, and two words at length three. None had
modular trace one. The rotational quotient replay gave the following
counts.

| Length | Canonical turn sequences |
| ---: | ---: |
| 35 | 163,617,805 |
| 37 | 619,094,385 |
| 39 | 2,349,384,031 |
| 41 | 8,939,118,925 |

The 12,071,215,146 canonical turn sequences yielded 22 modular
survivors. Both exact Laurent checks rejected every survivor. Calibration compared 224
direct exact traces and original Artin half-turn matrices through
length nine, including modular candidate-set agreement at four field
values. Brute binary enumeration independently checked the necklace
replay through length 13. The Nielsen kernel invariance is Lean
verified. The finite sweep and Laurent replays are external arithmetic.

## Replay

Run from the repository root. Set `REFLECTION_JOBS` to the desired
number of parallel processes. The two verifications reproduce the
direct and rotational coverage counts and check all modular survivors.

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
