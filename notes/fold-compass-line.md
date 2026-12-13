# Two variable runs and a return to one line

**Lean-verified.** Work in `Burau4.Compass.OpenSlot`. Take arbitrary
binary words \(l,m,r\), a direction \(d\) and nonnegative \(i,j\).
Consider the family

\[
             w(i,j)=l\,P^{6i}\,m\,d^{6j}\,r .
\]

Every pair of runs can be put in this form by absorbing their fixed
residues into the context and exchanging letters if needed. Let
\(s(i,j)=i+j\) for \(d=P\) and \(s(i,j)=i-j\) for \(d=Q\).

[`unique_or_all`](../Proofs/CompassSlotLinear.lean) proves that if
\(w(i,j)\) has zero corner, then either it is the only solution or
**every** nonnegative pair \((a,b)\) with \(s(a,b)=s(i,j)\) is a
solution, and none outside this set is. In particular two distinct
solutions in opposite directions produce infinitely many solutions.
This complements the [quadratic method for traces](fold-compass-slots.md)
by using the entire first column at a corner zero.

## What makes a family constant along the allowed pairs?

Write \(\delta=1-X+X^2\) and define

\[
 v_P=(1,-X,X)^t,\quad v_Q=(X,1,-1)^t,\qquad
 L_P=v_P(1,1,X),\quad L_Q=v_Q(X,1,X).
\]

These rank-one matrices satisfy \(L_d^2=\delta L_d\).
[`Carries m d`](../Proofs/CompassSlotAxis.lean) is the condition
\((\delta I-L_P)B_m v_d=0\). Equivalently \(B_m\) sends the line
of \(v_d\) to the line of \(v_P\) over the fraction field.

* [`collision`](../Proofs/CompassSlotData.lean) uses the
  [forced exponents](fold-compass-phases.md). Insertion of six P's
  preserves the integer scan. Six Q's add six to its last component.
  Two zeros must therefore have equal \(s\), and their columns agree
  after multiplying by \(1\) for equal letters or cross-multiplying
  by \(X^{6b},X^{6j}\) for opposite letters.
* Cancel \(B_l\) and [project](../Proofs/CompassSlotProjection.lean)
  with \(L_P\) and \(\delta I-L_P\). Put \(x_i=X^{6i}\).
  The identities
  \[
    \delta P^{6i}=L_P+x_i(\delta I-L_P),\qquad
    \delta Q^{6j}=(\delta I-L_Q)+x_jL_Q
  \]
  turn each equation into an equality of two values of \(A+x_j B\)
  or of \((A+x_j B)/x_j\). Two distinct indices force \(B=0\) or
  \(A=0\), respectively. Lean uses cleared denominators throughout.
  The two vanishing conditions are called `Flat m r d`.
* The component \(L_d B_r e_0\) never vanishes, by specialization at
  \(-1\). Hence `Flat` forces `Carries`. Conversely, the
  [polynomial pairing](../Proofs/CompassSlotForm.lean) shows that the
  complementary plane travels with the line. In particular
  [`Carries.intertwine`](../Proofs/CompassSlotTransport.lean) gives
  \(L_P B_m=B_m L_d\). This implies `Flat` for **every** suffix \(r\).

## A separate faithfulness criterion

The [cube relations](../Proofs/CompassSlotRelation.lean) give

\[
\begin{array}{ll}
 d=P &: P^3 B_m=B_m P^3,\\
 d=Q &: P^3 B_m Q^3=X^3 B_m .
\end{array}
\]

The second equality is a projective collision between different
positive words. The first is also a collision whenever \(m\) contains
a Q. Either such transport therefore disproves faithfulness, even
without a corner zero in the proposed family.

[`faithful_iff_line`](../Proofs/CompassSlotCriterion.lean) proves the
converse in a restricted form,

\[
 \rho\text{ is injective}
 \quad\Longleftrightarrow\quad
 \forall m,\quad (\delta I-L_P)B_{QmQ}v_P\ne0 .
\]

Indeed, a kernel would give a corner zero and hence an odd closed
square root. The [required-run theorem](../Proofs/CompassRequired.lean)
supplies two adjacent Q's on its cycle. Cut between them and repeat
the root twice. The resulting product is scalar and starts and ends
in Q, so it returns the line of \(v_P\).

The [return analysis](fold-compass-returns.md) recognizes these
returns from one scalar polynomial and gives lower bounds on the
number of Q's and the total length.

## A simultaneous restriction on shortest words

Choose a lexicographically last shortest corner zero, with \(P>Q\).
In a factor \(P^3 m Q^3\), a transport would delete the two triples.
In \(P^3 m P^3\) with a Q in \(m\), sliding the second triple to the
left would increase the word. The flipped word is lexicographically
first, so one slides the first triple to the right instead.
[`clear` and `Clear.unique`](../Proofs/CompassSlotNormal.lean) exclude
these transports in both orientations. Thus every pair of distinct
runs in this representative with both variable indices positive is
uniquely determined by its context and residues.

## Checks and limitations

Import `Proofs.CompassPhaseCriteria` for both reductions. The new
files were checked individually with Lean 4.36.0. Focused
`leanchecker -v` replays passed for `CompassPlane`, `CompassConjugation`,
`CompassCorner`, `CompassEnergy`, `CompassPhases`, `CompassOpenBound`,
`CompassFourMinority`, `CompassSlotLinear`, `CompassSlotTransport`,
`CompassSlotCriterion`, `CompassSlotNormal` and `CompassPhaseCriteria`.
The main theorems' axiom lists contain only `propext`, `Classical.choice`
and `Quot.sound`. A uniform exclusion of line returns for \(QmQ\)
would settle the problem. No such exclusion or return has been proved.
