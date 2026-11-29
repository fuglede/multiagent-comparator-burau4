# Ten alternating pivots at the two outside heights

The normalized first pairing is nonzero for every
alternating outside-height path with ten nonzero
pivot exponents and stable exponent one. The
frame reflection gives the corresponding assertion
for stable exponent minus one.

## Reduction to five profiles

Use \(u_i=-m_i\) at odd positions and \(u_i=m_i\)
at even positions, with both endpoints active.
There are eight interior positions. The
[subleading Laurent conditions](fold-alternating-pivots.md)
require at least two eligible exponents of each sign.
A sign with two or three eligible positions needs
at least two matching unit positions. A sign with
four eligible positions needs at least one matching
unit position.

If both signs have at most three eligible positions,
there must therefore be at least four unit positions.
This leaves exactly two eligible and two unit positions
per sign. A sign with five or more eligible positions
would leave the other sign with at most three eligible
positions and at most one unit position. If a sign
has exactly four eligible positions, the other sign
can have two, three, or four. With two, its two
required units leave none for the four-position sign.
With three, there is at most one unit position in total.
With four, there are none. Thus only the two-per-sign
case can occur.

For the positive sign, two eligible positions with
one exponent exceeding two require a pattern \(1,2,1\)
around the other eligible position. The remaining
eligible position is separated from that triple and
is adjacent to neither unit. If both eligible entries
are two, a unit adjacent to both is already excluded.
The second correction
\((2-n_1)(2-n_2)-b\) then forces either the same
triple with a separate eligible position or the
consecutive pattern \(2,1,1,2\). The latter has one
unit neighbor for each of its two eligible positions,
and the two unit positions are adjacent. Laurent
inversion gives the same choices for the negative sign.

Each sign therefore occupies a consecutive block
of four or a consecutive triple and a separated
singleton. Up to reversing the \(u\)-list and changing
all its signs, the interior has the following five
forms. The reversal is the transpose-and-swap symmetry
of the [outside pairing](fold-second-pairing-jet.md).
The variables \(h,k\) are integers at least two.

| Interior \(u\)-list | Quadratic constant when \(H=0\) |
| --- | ---: |
| \(2,1,1,2,-2,-1,-1,-2\) | \(7\) |
| \(1,2,1,-2,-1,-1,-2,h\) | \(-h-3\) |
| \(1,2,1,-1,-2,-1,h,-k\) | \(-hk\) |
| \(1,2,1,-k,h,-1,-2,-1\) | \(-2(h+k)\) |
| \(h,-1,-2,-1,1,2,1,-k\) | \(-hk\) |

For two blocks of four there is one order up to
the symmetries. For a block of four and a triple
with singleton, the triple and singleton flank
the other sign. For two triples with singletons,
there are four sequences of run lengths when the first
sign is positive. Reversal followed by negation
identifies \((3,3,1,1)\) with \((1,1,3,3)\) and fixes
the other two sequences. This leaves the three shown.

## Exact endpoint elimination

Write \(u_1=a\), \(u_{10}=f\), and
\[
H=\sum_{i\text{ odd}}m_i,\qquad
L=\sum_{\substack{i<j<10\\i\text{ odd},\ j\text{ even}}}m_i m_j.
\]
The quadratic coefficient divided by 72 is \(L+Hf\).
If \(H=0\), this reduces to the constant listed in
the table, which is nonzero for \(h,k\ge2\).
Thus \(H\ne0\) and the only possible final endpoint
is \(f=-L/H\). The nonzero endpoint requires \(L\ne0\).

Compute the derivatives of orders three through six
at \(\lambda=\exp(v)\), \(v=0\), using the same
[active-block recursion as for six pivots](fold-six-outside-pivots.md).
Substitute \(f=-L/H\), clear denominators, and discard
factors known to be nonzero. Let \(N\) be the product
of the distinct irreducible factors of
\(HL\prod_{i<10}m_i\) over the rationals.
The four remaining square-free products must
vanish. In table order their reduced Gröbner bases
have 1, 3, 3, 8, and 3 elements. The remainder
of \(N^2\) is zero in every case. This contradicts
\(N\ne0\) and completes the five exclusions.

This is a paper reduction with exact rational
elimination. The replay also independently
reconstructs the derivatives from original Artin
matrices at the 210 points of the degree-six
interpolation simplex for each of the five profiles.
It uses SymPy 1.13.3 for the rational ideal arithmetic.

```sh
python3 -B notes/fold-ten-outside-pivots.py
```
