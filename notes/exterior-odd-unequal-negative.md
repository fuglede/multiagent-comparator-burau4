# Consecutive negative costs with unequal couplings

Use the [symmetric cone at the two rational points](exterior-odd-isolated-negative.md).
A positive-cost interval supplies \(|Y|\ge |U|/2\).
It can be followed by a run of negative-cost pairs. In each
pair the costs are distinct. A pair with its smaller cost
first retains the lower bound on \(|Y|\), so another pair
can follow it. Either ordering is allowed for the final
pair. The run can also end with a single negative cost
when all previous pairs retain the bound.

## Dominance of one of the two couplings

Let \(x=1/10\), so the coupling magnitudes are \(x^{d_i}\).
Two distinct negative integer costs give magnitudes at
least ten, with one at least ten times the other. Write
\(u=|U|\), \(P=|r_1Y|\), and \(Q=|r_2Y_1|\).
The cone and the first transfer give
\[
|r_1|u/2\le P\le2|r_1|u,\qquad
P-1.145u\le |U_1|\le P+1.145u,\qquad
0.873u\le |Y_1|\le1.127u.
\]
The verified large-coupling step preserves the symmetric
cone, so the centered coefficient estimates apply again.

If \(|r_1|\ge10|r_2|\), then \(P\ge50u\) and
\(Q\le0.23P\). This places \(|U_1|\) between \(0.975P\)
and \(1.025P\), giving \(|U_2|\ge0.6P\) and
\(|Y_2|\le1.2P\). Since \(|V_2|=Q\), the cone survives.
The upper bound \(|U_2|\le1.41P\) and the lower bound
\(|Y_2|\ge0.873(0.975P)\) also give
\(|Y_2|\ge|U_2|/2\).

If \(|r_2|\ge10|r_1|\), then
\(Q\ge0.873|r_2|u\), while
\(|U_1|\le(17/8)|r_1|u\le Q/4\).
Consequently \(|U_2|\ge0.7Q\),
\(|Y_2|\le1.127Q/4\), and \(|V_2|=Q\).
This also preserves the cone.

Both estimates give \(|U_2|\ge |U|\).
They apply regardless of the signs of the couplings.

## Closed compositions

The initial positive cost supplies strict gain relative
to its Laurent scale and the required lower bound on the
second coordinate. Each following pair beats its own
Laurent scale. A final single negative interval, when
present, uses the existing large-coupling estimate. Lean
composes a run of arbitrary length and then combines the
resulting blocks with compatible boundary frames.
At \(t=-10\) these certificates can also be concatenated
with the [zero-cost triple certificates](exterior-odd-zero-triples.md).
[Lean proof and cyclic transfer](../Proofs/ExteriorOddUnequalNegative.lean)

One smoke word uses action-ordered magnitudes
\(4,1,4,1,6,9,6,9\) and run indices \(0,1,0,1,1,0,1,0\).
It contains the consecutive costs \((-1,-2)\), and its first-order
coordinates at \(t=-1\) agree with the identity. Another smoke word
uses five consecutive negative costs \((-3,-1,-5,-2,-1)\).
Both pass at each rational point. A third smoke check concatenates
the five-cost run and a zero-cost triple at \(t=-10\).

## Verification

~~~sh
lake build +Proofs.ExteriorOddUnequalNegative
lake env leanchecker Proofs.ExteriorOddIsolatedNegative
lake env leanchecker Proofs.ExteriorOddUnequalNegative
python3 scripts/tasks lint
~~~

The separate kernel replays, folding checks, and axiom
audit passed. The exported detection theorems use only
the challenge's three permitted axioms.
