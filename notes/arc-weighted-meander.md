# The four-strand pairing on a weighted meander path

Use the lane conventions of the [width-two calculation](arc-width-two.md).
Let \(L,R\) be the left and right return permutations on the scaled
odd lanes \(0,\ldots,h-1\), and put \(J(x)=h-1-x\). The permutations
\(U=JL\) and \(V=RJ\) are involutions. They give two matchings on
the same ordered set of lanes, as in a meander. Each matching reflects
contiguous blocks in the middle interval. An outer band gives one more family of nested
edges joining the two ends. The right matching has two fixed vertices,
\(C=(c-1)/2\) and \(J(D)\) with \(D=(d-1)/2\). The left matching has
no fixed vertex. [Arc normal form](arc-pair-search.md)

Put \(T=VU=RL\). The right involution reverses \(T\) and fixes
\(C\). Hence the vertices visited on the alternating path are
\(T^j C\) and \(UT^j C=T^{-j-1}C\) for successive \(j\). The cycle
on the odd lanes has length \(h\) exactly when this path visits every
vertex and ends at \(J(D)\). This is the connected-track criterion since
every component meets rail 14 and reversal exchanges the two lane
parities.

## Integer heights and crossing terms

On a left edge traversed from \(x\) to \(y\), the deck change is
\(\operatorname{sgn}(y-x)\), doubled on a band edge. On a right
edge it is \(\operatorname{sgn}(x-y)\), likewise doubled on a band
edge. These signs follow from the cap thresholds. In original
lane indices \(\ell,\ell'\), one return through a cap is clockwise
exactly when \(\ell+\ell'<2h\). With a left band, a middle
three-turn return has net step of the middle \(p_2\) turn. Its
cap index is \(\ell-2h+2b\) and its outgoing lane index is
\(\ell-2(h-b)\), giving the same inequality. Each band edge
traverses both caps with the same sign. Substituting the two
meander orientations gives the signs above.

Start the path at height zero. For a left edge with height change
\(d=\pm1\), let \(m\) be the smaller of its heights. Its term is
\(-dt^m\) for a single \(p_1\) turn, \(dt^{m+1}\) for a single
\(p_2\) turn, and \(dt^{m-1}\) for a three-turn return. The
left-band terms cancel within that return. Right edges have
no crossing terms. Thus each left edge contribution is a signed
monomial times \((t^{H_{\rm out}}-t^{H_{\rm in}})/(t-1)\).
One can study the polynomial using the signed height distributions
of the two matchings, without tracking the other rail states.
The ordered edge measures in the ordinary meander literature give
the corresponding unit-height convention.
[Coll, Magnant, and Wang, §4.2](https://arxiv.org/pdf/1206.2705#page=16)

## Exact replay and an extremal counterexample

The independent lane evaluator agrees with the weighted path on
54,485 distinct eligible tracks through 26 crossings. The replay
checks connectivity for every track and compares the full Laurent
polynomial, including the deck shift from the initial cap, for all
36,497 connected tracks.
For \((a,b,c,d,h)=(132,24,77,111,156)\) the raw crossing range is
\([-2,10]\), but both endpoints cancel. The surviving polynomial
in the meander lift is
\[
-3t+5t^2-7t^3+4t^4+t^5-5t^6+7t^7-4t^8+2t^9.
\]
It vanishes at \(-1\), as do the two further exact fixtures.
These examples rule out relying on the survival of a raw extreme
in the balanced case. The meander formula and its replay give a
way to measure cancellation inside the path.

```sh
python3 -B notes/arc-weighted-meander.py
```
