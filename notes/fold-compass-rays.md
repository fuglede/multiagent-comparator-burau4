# Four lines and a common period

Import [`Proofs.CompassRayCriteria`](../Proofs/CompassRayCriteria.lean).
The theorems below are in `Burau4.Compass.Ray`. Use the
[binary matrices](fold-compass.md) \(B_w\), with \(P\) encoded by
`true` and \(Q\) by `false`. An odd square is an odd-length closed
word whose matrix squares to \(X^{2h(w)}I\).

Two tests follow from the same formulas for long runs.

* When several runs grow together, their directions and positions
  give a word on **four generators**. Infinitely many zeros of any
  one matrix entry require this word to reduce freely to the identity.
  For square solutions, apply the test to the doubled family.
* For a shortest corner zero, take any multiple \(s>0\) of three.
  Replace each run length by its remainder modulo \(s\). If at least
  one run shrinks, the residual length must be at least \(s-2\).
  The same holds for a shortest odd square with \(6\mid s\).
  The allowance of two is independent of the number of runs.

Both tests are necessary. They give no bound here on the number of
runs in an arbitrary shortest solution.
The [sixth-root argument](fold-compass-cusp.md) gives another
cancellation test with infinitely many labels, an exact degree
formula and a separate criterion for independent lengths.

## A family that passes every signed count

For positive \(m,n\) and arbitrary fixed words \(u,v\) put
\[
  w_k = u\,P^{6km}Q P^{6kn}P^2 Q^{6km}Q^2P Q^{6kn}v .
\]
[`crossing_full`](../Proofs/CompassRayExample.lean) proves that
**all nine entries of \(B_{w_k}\) are nonzero** whenever
\(6k>|u|+14+|v|\). The four growing slots in the middle have
axis labels \(1,3,1,3\) and signed powers \(-m,-n,m,n\).
The net power on every line is zero, yet none of the neighbors
can cancel. Fixed prefixes just permute the labels and fixed
suffixes do not change them.

## The four-line test

A `List Cmd` prescribes fixed letters and slots growing by
\(6km\) copies of one letter, with \(k\) common and \(m\) specific
to the slot. Write \(w_k\) for `word k l`, \(b=|w_0|\) for the
number of fixed letters and \(r\) for the number of slots. Use
\(D=1-X+X^2\) and the two rank-one operators \(U,R=-J\) of the
[two-slot calculation](fold-compass-slots.md). Form a matrix over
\(\mathbb Z[X][Y]\) by keeping fixed letters and using
\[
   U+Y^m(DI-U)\quad\text{for P},\qquad
   (DI-R)+Y^mR\quad\text{for Q}.
\]
[`sample_form`](../Proofs/CompassRay.lean) proves
\(F(X,X^{6k})=D^r B_{w_k}\). Each coefficient in \(Y\) has
\(X\)-degree at most \(W=b+2r\). If \(F_{ij}\ne0\) vanishes at
\(Y=X^{6k}\), divide it by \(Y-X^{6k}\). At the lowest nonzero
index of the quotient the corresponding coefficient of \(F_{ij}\)
is a nonzero multiple of \(X^{6k}\). Thus \(6k\le W\).
See [`Width.sample_zero`](../Proofs/CompassRayWidth.lean).

Now specialize **only** \(X=-1\), leaving \(Y\) independent.
The fixed letters are signed permutations. The four lines are
spanned by
\[
   v_0=(1,1,1),\quad v_1=(1,1,-1),\quad
   v_2=(1,-1,1),\quad v_3=(1,-1,-1).
\]
Set \(L_i=v_i v_i^t\). P slots start at line 1 and Q slots at
line 2. Move signed permutations to the right using
[`turn_line`](../Proofs/CompassRayAxes.lean). The table shows the
image of each label.

| Fixed letter | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| P | 2 | 1 | 3 | 0 |
| Q | 1 | 3 | 2 | 0 |

In the resulting product a slot has the form
\(Y^a L_i+Y^b(3I-L_i)\). Its signed power is \(a-b\).
Consecutive factors on the same line combine by adding their
powers, up to a nonzero scalar. Equal exponents give a scalar
matrix and the factor can be dropped.
[`cancel_scaled`](../Proofs/CompassRayCancel.lean) proves the
resulting reduction preserves the matrix up to a nonzero factor.

For each remaining factor remove \(Y^{\min(a,b)}\) and take the
constant coefficient modulo three. It is \(\pm L_i\).
The inner product of distinct sign vectors is \(1\) or \(-1\).
Hence a nonempty reduced product has nonzero entries everywhere,
including after the final signed permutation. See
[`Reduced.full`](../Proofs/CompassRayFull.lean).
In particular, when `cancel (axes l)` is nonempty,
[`entry_bound`](../Proofs/CompassRayCutoff.lean) forces \(6k\le W\)
for any zero entry. If the test fails on `l++l`, a square requires
\(3k\le W\).

The check can be run on the integer labels alone.

```lean
import Proofs.CompassRayCriteria
open Burau4.Compass.Ray
#eval (cancel (axes (crossing 2 3))).map (fun a => (a.a.val,a.n,a.m))
-- [(1, 0, 2), (3, 0, 3), (1, 2, 0), (3, 3, 0)]
```

The [earlier progression theorem](fold-compass-pumping.md) produces
slots by simultaneous approximation. [`corner_shift` and
`square_shift`](../Proofs/CompassRayTest.lean) apply the reduction to
**every** shift satisfying those estimates.

## Deleting multiples of a common period

For \(s=3k>0\), put \(H=(-X^3)^k-1\). Deleting a block of length
\(s\) changes the matrix up to a sign. More precisely, for the full
word \(w\) and residual word \(r\),
\[
                H\mid D(B_w-\epsilon B_r)
\]
entrywise, with \(\epsilon^2=1\). This follows from the
[triple powers](../Proofs/CompassTriples.lean). For several
deletions use \(AC-BE=(A-B)C+B(C-E)\) to keep just **one**
factor \(D\) in the congruence. Since \(\deg H=s\), a zero entry
of \(B_w\) remains zero in \(B_r\) if \(|r|+2<s\).
See [`common_entry`](../Proofs/CompassCommonBound.lean).

For an odd square use \(s=6k\). Then \(H=X^s-1\), the sign is
positive, and closure and parity are preserved. The trace criterion
gives
\[
         X^s-1\mid D(X^{h(w)}-\operatorname{tr} B_r).
\]
Take \(a=h(w)\bmod s\). When \(|r|+2<s\) and \(a+2<s\), comparison
of degrees gives \(\operatorname{tr}B_r=X^a\). The derivative
[`trace_center`](../Proofs/CompassRayJet.lean) for **any** closed
word gives
\[
           (\operatorname{tr}B_r)'(-1)
                      =-h(r)\operatorname{tr}B_r(-1).
\]
Its proof tracks values and first derivatives along the signed
permutation at \(-1\), with endpoint corrections \(1,0,2\).
Thus the monomial forces \(a=h(r)\).

If \(a=s-1\) or \(s-2\), the wrapped polynomial \(D X^a\bmod
(X^s-1)\) still has degree \(s-1\). This forces \(|r|=s-3\).
The height changes by a multiple of \(2k\), so these cases require
\(r=Q^{s-3}\) and \(r=P^{s-3}\), respectively. The wrapped constant
terms are \(-1,1\), whereas the actual constants of \(D\operatorname{tr}B_r\)
are \(2,-1\). [`trace_bound`](../Proofs/CompassCommonTrace.lean)
rules out both exceptions and [`rem_descent`](../Proofs/CompassRayDescent.lean)
gives the claimed smaller odd square.

## Verification and remaining goal

[`faithful_iff_closed` and `faithful_iff_open`](../Proofs/CompassRayCriteria.lean)
retain the finite sets for each run count and impose the new tests.
The closed version tests every rotation. A uniform exclusion or an
explicit witness is still needed. The modules were checked individually
with Lean 4.36.0. Focused `leanchecker -v` replays passed for
`CompassRayFull`, `CompassRayCancel`, `CompassRayTest`,
`CompassRayExample`, `CompassRayJet`, `CompassCommonTrace` and
`CompassRayCriteria`. The main theorems use only `propext`,
`Classical.choice` and `Quot.sound` in the axiom audit.
