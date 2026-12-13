# Quadratic length bound for every corner zero

**Lean-verified.** Use the [binary matrices](fold-compass.md) \(P,Q\)
and write \(B_w e_0=(f,A,B)^t\). If \(f=0\) as a polynomial, \(N=|w|\)
and \(m=\min(\#P,\#Q)\), then

\[
             \boxed{4\le m,\qquad N\le m^2+m.}
\]

See [`corner_short_minority`](../Proofs/CompassOpenBound.lean) and
[`corner_four_minority`](../Proofs/CompassFourMinority.lean). This
improves the earlier [exponential bound](fold-compass-gaps.md) for
open paths. Neither minimality nor a square hypothesis is needed.
The separate [bound on odd closed roots](fold-compass-swaps.md)
still applies to those roots.

## Two powers determine the whole column

Put \(U=A+B,\ V=A+XB+(1+X)f\) and \(g^*(X)=g(X^{-1})\).
[`column_norm`](../Proofs/CompassEnergy.lean) proves

\[
           UU^*+VV^*-(X+X^{-1})ff^*=2.
\]

Lean clears the denominator with \(X^{N+1}\) and uses `reflect` to
reverse coefficients. Each letter preserves the pairing up to the
extra power of \(X\) needed to clear the new denominator.

At \(f=0\), both \(U(1)\) and \(V(1)\) are \(\sigma=(-1)^N\).
The constant coefficient gives a sum of squares of integers equal
to two. Each polynomial contributes at least one, so
[each is a signed power](../Proofs/CompassPhases.lean). Conversely
two such powers force \(ff^*=0\). Thus

\[
     f=0\quad\Longleftrightarrow\quad
     U=\sigma X^a,\quad V=\sigma X^b\quad\text{for some }a,b\ge 0.
\]

In particular \((1-X)B=\sigma(X^a-X^b)\) and
\((1-X)A=\sigma(X^b-X^{a+1})\). Each of the two remaining
entries is zero or has coefficients of the same sign and magnitude
one on one interval. The formulas include the cases \(a=b\) and \(a+1=b\).

Set \(n=N+\#P,\ \tau=n\bmod 3\). A zero requires \(\tau\ne 0\).
At \(-1\) the step matrices are signed permutations. The
[derivatives along the permutation](../Proofs/CompassRayJet.lean)
give [`phase_center`](../Proofs/CompassPhaseCenter.lean),

\[
                3(a+b)=2n+\tau .
\]

Differentiating \(V-U=(X-1)B\) at \(1\) gives \(b-a=\sigma B(1)\).
Both exponents can therefore be predicted using only integers.

## The endpoint correction

Let \((c_0,c_1,c_2,M)\) be the existing
[`scanMoment`](../Proofs/CompassScan.lean), initialized at
\((1,-1,1,1)\). Start the same recurrence instead at \((1,0,0,0)\)
to obtain \((p_0,p_1,p_2,J)\). The
[second scan](../Proofs/CompassPhaseScan.lean) computes the normalized
column at \(1\) and the signed derivative of \(f+A+XB\) there.
For a corner zero this gives \(p=(0,1-(b-a),b-a)\) and \(J=b\).
The scans read from the right. Their common updates are

\[
 P:(x,y,z,t)\mapsto(2-z,-x,-y,t),\qquad
 Q:(x,y,z,t)\mapsto(2-y,-z,-x,t-z).
\]

Writing \(\Delta=p-c\), [`moment_area`](../Proofs/CompassArea.lean)
gives the exact correction

\[
       2(J-M+1)=\Delta_1(c_0-1)-\Delta_0(c_1+1).
\]

The first three differences undergo signed permutations, and
the \(c_i\) are odd. At a zero the [endpoint calculation](../Proofs/CompassAnchor.lean)
forces \(c_0=\pm1\) and \(p_2=c_2+(\tau-1)c_0\).
Consequently `phaseIndices` recovers both exponents from the original
four-integer scan, with no polynomial evaluation.

If \(c_0=1\), put \(r=Qw\). Otherwise put \(r=w\). The correction
and exponent sum give \(2n+4\tau=6M(r)\) in the first case and
\(2n+4\tau=6M(r)-6\) in the second.

## Exact pair count

For \(q=\#Q(w)\), define \(H_i(r)\) to count the Q's in \(r\)
whose strict prefix has \(\#P-\#Q\equiv i\bmod 6\). Put
\((x,y,z)=(H_2+H_5,H_0+H_3,H_1+H_4)\),
\(D=(x-y)^2+(y-z)^2+(z-x)^2\).
Let \(K\) count pairs of Q's, in word order, with
\(\#P-\#Q\equiv 2,3\bmod 6\) strictly between them. Compute both
statistics on \(r\). Substituting the
[closed formula for the scan](../Proofs/CompassPairs.lean) proves
[`corner_pairs`](../Proofs/CompassOpenBound.lean),

\[
  2N+2\tau+D+12K =
  \begin{cases}
     2q^2+2q+2 & c_0=1,\\
     2q^2-2q   & c_0=-1 .
  \end{cases}
\]

Nonnegativity and the symmetry exchanging \(P,Q\) give the bound.

For \(q=3\), the previous lower bound \(N\ge11\) and
\(\tau\ne0\) leave only \(N=11,\tau=1\). Then \(c_0=1,D=2,K=0\).
[`three_descending`](../Proofs/CompassOpenThree.lean) forces the Q
residues **in the original word** to be \(0,5,4\), once each.
The order follows because any step of \(+1\) or \(+2\) between two
of these residues would contribute a pair. Thus each P gap before
a Q has length a multiple of six. With eight P's, at most one such
gap is positive. There are at most three direction changes, contradicting
[`corner_four_changes`](../Proofs/CompassOpenTurns.lean).
No enumeration of binary words is needed.

## How to use the reduction

[`faithful_iff_predicted`](../Proofs/CompassPhaseCriteria.lean)
asks whether the two predicted powers can occur together. For each
\(m\ge4\), `phaseFamily m` is finite. It also imposes the
[periodic tests](fold-compass-rays.md) and the
[two-slot restrictions](fold-compass-line.md) in both orientations.
The remaining issue is to exclude all \(m\), or find an actual zero.
A zero would supply an explicit kernel braid by
[`witness_spec`](../Proofs/CompassObstructions.lean).
