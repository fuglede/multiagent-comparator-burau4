# Isolated negative incoming costs

For odd negative unit runs, write the incoming cost in
action order as
\[
d_i=1+m_{i-1}-m_i+3k_i,
\]
where \(m_i\) is the positive magnitude and \(2k_i+1\) the
negative run length. Consider any nonempty cyclic profile
whose costs are all nonzero and whose negative costs are
separated by positive costs. Pair each negative cost with
its immediately preceding positive cost, and keep the
unused positive costs as single intervals. The rational
transfer detects this profile at both \(t=10\) and \(t=-10\).

## Absolute coordinate estimates

Use the [shared rational transfer](exterior-odd-negative-point.md),
with \(x=1/10\) and inverse parameter \(z=\pm x\).
The coupling satisfies \(|r_i|=x^{d_i}\). A positive cost
therefore has \(|r_i|\le x\), and a negative cost has
\(|r_i|\ge10\). Use the symmetric cone
\[
|U|>0,\qquad |Y|\le 2|U|,\qquad |V|\le 2|U|.
\]
Write the transfer as \((U',Y',V')=(A+rY,B,rY)\), where
\(A=\eta U-cV\) and \(B=\xi U+gV\).
The shared coefficient estimates \(7/8\le \eta,\xi\le9/8\),
\(|c|\le1/100\), and \(|g|\le1/1000\) give
\[
\frac{171}{200}|U|\le |A|\le\frac{229}{200}|U|,\qquad
\frac{873}{1000}|U|\le |B|\le\frac{1127}{1000}|U|.
\]

For a positive cost, \(|rY|\le |U|/5\), so
\[
\frac{131}{200}|U|\le |U'|\le\frac{269}{200}|U|.
\]
The output lies in the symmetric cone, and the lower bound
on \(|B|\) gives \(|Y'|\ge |U'|/2\).

For the negative step of a pair, that extra lower bound on
the incoming second coordinate gives \(|rY|\ge5|U|\).
The reverse triangle inequality yields
\(|U'|\ge771|U|/200\). Also \(|V'|=|rY|\le |U'|+|A|\),
so the cone survives the pair. Both steps have strict gain
relative to their normalizing factor \(x^{2k_i+1}\).
The compatible boundary frames give a single Laurent
certificate for the whole cyclic product.
[Lean proof and cyclic transfer](../Proofs/ExteriorOddIsolatedNegative.lean)

The smoke check repeats positive magnitudes \(1,4\) with
run indices \(1,0\) four times in action order. Its costs
alternate between 7 and \(-2\). Every rise changes magnitude
parity and has even \(k\). The first-order coordinates at
\(t=-1\) agree with the empty product, and the cyclic proof
detects the folding word at both rational points.

## Verification

~~~sh
lake build +Proofs.ExteriorOddIsolatedNegative
lake env leanchecker Proofs.ExteriorOddRationalPoint
lake env leanchecker Proofs.ExteriorOddIsolatedNegative
python3 scripts/tasks lint
~~~

The kernel replays passed. The exported detection theorems
use only the challenge's three permitted axioms.
