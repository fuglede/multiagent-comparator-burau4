# Eight affine families of width-four arc bands

Let \(n=2q\) be the positive even geometric intersection count.
Consider connected tracks with exactly one zero connector and
an end band of width four in the original lane indices. The
finite census through \(n=240\) gives 474 tracks with
\(P(-1)=0\), all on the following weight lines. The affine
calculation proves the derivative formulas on these lines for
every \(q\ge2\). The classification of balanced weights above
the finite census remains open.
[Arc replay](arc-pair-search.md) · [Width-two return conventions](arc-width-two.md)

| Parity of \(q\) | \(a\) | \(b\) | \(c\) | \(d\) | \(h\) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Even | \(7q-2\) | \(3q-2\) | \(q+3\) | \(3q+1\) | \(4q\) |
| Even | \(5q+2\) | \(q+2\) | \(3q+1\) | \(q+3\) | \(4q\) |
| Odd | \(5q+1\) | \(q+1\) | \(q+2\) | \(3q+2\) | \(4q\) |
| Odd | \(7q-1\) | \(3q-1\) | \(q+2\) | \(3q+2\) | \(4q\) |
| Odd | \(3q-1\) | \(q+1\) | \(3q+2\) | \(q+2\) | \(4q\) |
| Odd | \(5q+1\) | \(q+1\) | \(3q+2\) | \(q+2\) | \(4q\) |
| Odd | \(5q+3\) | \(q+3\) | \(q+2\) | \(3q+2\) | \(4q+4\) |
| Odd | \(3q+5\) | \(q+3\) | \(3q+2\) | \(q+2\) | \(4q+4\) |

The result is
\[
P(-1)=0,\qquad
|P'(-1)|=\begin{cases}
q(q-2)/2 & q\text{ even},\\
(q+1)(q+3)/2 & q\text{ odd}.
\end{cases}
\]
At the two \(q=2\) cases, the exact Laurent replay instead
gives \(|P'(1)|=8\). Thus no track on these lines has zero
integral Laurent pairing. Since \(P(-1)=0\), the magnitude
of the derivative there is independent of the sign and deck
shift used for the lift.

## Counting balanced widths

Put \(k_L=a+b-h\), \(k_R=c+d-h\), and
\(b_L=\min(k_L,2b-k_L)\). If \(k_R=4\) the left return is
a full rotation, \(h=2n\), and \(c+d=h+4\). The two
possibilities on the left are \(a=h-b\) and \(a=h+b\).
If \(b_L=4\), then \(k_R=0\), \(c+d=h\), and \(h=2n+4\).
The two possibilities are \(a=h+4-b\) and \(a=h+b-4\),
with \(b\ge4\). The identity for \(h\) in this case follows
from \(n=(a+b)/2-\min(b,k_L)\). The endpoint inequalities
give \(b,c,d<h\), so the displayed cases are finite at
each level.

The return maps and parity rules are the same as for the
width-two analysis with the actual band width substituted.
On the scaled odd lanes \(C=(c-1)/2\) and \(J(D)\),
where \(D=(d-1)/2\), are distinct fixed points of the
reversing involution \(RJ\). The formulas
\(R(J(C))=C\) and \(R(D)=J(D)\) hold because the cap
indices are in the middle interval and \(c+d=h+k_R\).
A single orbit must reach \(J(D)\) from \(C\) for the
first time after \(h/2\) returns, and conversely this
first arrival gives an orbit of length \(h\). Reversal
exchanges the odd and even lane orbits. Every component
visits rail 14. At the left connector, an incoming lane
on rail 8 at \(p_1\) goes back onto rail 10 since its
index is below \(k_L<2a-k_L\). An incoming lane at \(p_2\)
either returns to rail 14 or reaches that \(p_1\) case.
At the right connector the inequalities \(k_R<c,d\)
send an incoming lane at either cap back to rail 14.

A left return outside its band contributes one crossing
after the local empty bigons cancel. Every left or right
band hit reverses the sign of subsequent evaluated
crossings at \(-1\). The native census computes the
signed count while tracing the half-cycle from \(C\).
The full Laurent lane evaluator independently confirms
all 50 balanced tracks through 28 intersections.
The census through 240 matches the eight profiles in
the table.

## Symbolic travel and the derivative

For \(q\ge48\) split the parameter into the 24 classes
\(q=q_0+24k\), \(48\le q_0<72\), \(k\ge0\). In every
class the weights are affine in \(k\). The replay checks
the unsimplified endpoint and switch inequalities in
that parameter. The gcd condition follows because the
larger of \(c,d\) minus three times the smaller is \(-8\)
or \(-4\), with both cap weights odd.

At a rail switch, the outgoing index and the endpoints
of the admissible range are affine in \(k\). Split the
range at the weight of the left small rail, after
subtracting the accumulated index shift. Each resulting
piece has constant crossing and deck-step data and an
affine translation of its index. Compose the pieces for
the left and right returns. The profiles with a shift
near half a turn use the composition of two full
returns. This puts the long runs into pieces with
constant index increments.

Track an affine lane index and remaining budget of
returns. In a piece with constant index increment \(d\),
the number of repetitions is the distance to the upper
or lower bound divided by \(|d|\), rounded down and
increased by one, capped by the turn budget. The replay
checks that each division gives an affine function in
the residue class. Pieces with nonconstant increment are
traversed one at a time. The calculation reaches the
terminal lane and checks that neither the initial lane
nor the terminal lane occurs prematurely. The 96 profile
and residue-class combinations use at most eight pieces.

If a repeated piece starts at level \(e\), has deck step
\(d\), and contributes a crossing with sign \(s\) at
offset \(v\), its repetitions pair the exponents
\(e+v+jd\) with the common sign \(s\). For \(P(-1)\)
sum \((-1)^{e+v+jd}s\). To obtain \(P'(-1)\), include
the additional factor \(-(e+v+jd)\).
The starting level and repetition count have fixed
parity in each residue class. These sums are polynomials
in \(k\) of degree at most two, including when the signs
alternate because \(d\) is odd. The replay compares the
three determining values with the stated formulas and
checks the starting value against the full Laurent
lane evaluator. Below \(q=48\) it uses the full exact
Laurent polynomial at every weight in the table.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic notes/arc-width-four.cpp -o /tmp/arc-width-four
/tmp/arc-width-four 240 > /tmp/arc-width-four.tsv
python3 -B notes/arc-width-four.py /tmp/arc-width-four.tsv
~~~

The symbolic proof uses exact affine inequalities and
integer sums. The classification through 240 is a
separate finite computation.
