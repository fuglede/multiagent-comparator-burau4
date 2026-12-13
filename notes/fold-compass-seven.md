# Recovering seven integer indices from a matrix product

**Lean-verified.** Import `Proofs.CompassSevenTests` and open
`Burau4.Compass.Seven`. In the [normalized frame](fold-turn-intervals.md)
write \(A\) for the matrix of the first generator, \(E\) for the edge
reflection and \(S\) for the swap. Put
\[
  U_i=A^i E A^{-i} S,\qquad
  W(i_1,\ldots,i_n)=U_{i_1}\cdots U_{i_n},\qquad i_j\in\mathbb Z .
\]
This is `pathM`, a product of singleton turns. There is no restriction
on neighboring indices or on their magnitudes.

For lists of arbitrary length the [jump sum obstruction](fold-compass-parity.md#positive-products-and-unit-sums)
requires both unit sums in any collision. It yields uniqueness on all
weakly increasing lists, and independently on all weakly decreasing lists.

[`pathM_seven`](../Proofs/CompassSevenStrings.lean) proves
\[
      W(p)=W(q),\quad |p|\le7 \quad\Longrightarrow\quad p=q .
\]
The following are consequences.

* In any collision of two distinct positive words on the normalized
  folding matrices \(b,a^{-1}\), **each word uses each letter at least
  eight times**. In particular there are no collisions at any length
  with seven or fewer occurrences of one generator. See
  [`minority`](../Proofs/CompassSevenMinority.lean).
* The [single excursion](fold-compass-heights.md) in the binary
  reduction requires \(q\ge31\), where \(q\) counts Q steps in the
  expanded word. The earlier bound was 27.
* A reduced matrix identity with exactly two turns of length two
  and all other turns of length one must have at least **fourteen
  turns** and sixteen atoms. The two sides have equal length.
  [`long_path`](../Proofs/CompassSevenOpposite.lean) gives this
  for the displayed cyclic cut below.
* [`faithful_iff_separate`](../Proofs/CompassSevenTests.lean) expresses
  faithfulness as exclusion of this family of two-double identities
  and the remaining multi-excursion trace identities. Both questions
  remain unbounded.

## The seven-turn calculation

Use the [twisted turn coordinates](fold-turn-mass.md), with
\(t=-z,\ T^i=z^i,\ P=1+z+z^{-1},\ J=1-P^2\). Write \(c(L)\) for
the first column of \(W(L)\) after substitution. Each factor acts by
\[
 (x,y,w)\longmapsto (y,-P x+B_i w,C_i x+P w),
 \qquad B_i C_j=J T^{i-j}.
\]
The second input vector goes to the first, independently of \(i\).
Thus the first two columns of the seven-turn product give the first
columns of both the full product and the product without its final
turn.

Suppose two lists \((r,a,b,c,d,e,f)\) and
\((r',a',b',c',d',e',f')\) give the same matrix. Define
\[
\begin{aligned}
 L(a,b,c,d,e)&=P^2(P T^{a-e}-T^{a-c}-T^{c-e})+J T^{a-e+d-b},\\
 D(b,c,d,e)&=P T^{b-e}-T^{d-e}-T^{b-c},\\
 F(r,a,b,c,d,e)&= T^{r-a}(P+T^{c-e}+L(a,b,c,d,e))-P D(b,c,d,e).
\end{aligned}
\]
The middle entries for five and six factors are \(-P^3+J L\) and
\(PJ F\). The right-hand six factors contribute the first entry
of the full column. [`read_matrix`](../Proofs/CompassSevenReadings.lean)
extracts equality between the primed and unprimed values of
\[
 \begin{gathered}
 L(a,b,c,d,e),\qquad F(r,a,b,c,d,e),\qquad F(a,b,c,d,e,f),\\
 T^{-r}(D(b,c,d,e)+P F(r,a,b,c,d,e)),\qquad b-c+e-f-r .
 \end{gathered}
\]
For the last reading, \(B_0 c(r,a,b,c,d,e,f)_2\) is
\(T^{b-c+e-f-r}\) modulo \(P^2\), using zero-based indices.
The [cube-root jet](fold-three-cover.md) recovers the exponent exactly.

Use the integer moments \(\mu_j(\sum h_i z^i)=\sum h_i i^j\).
These are the derivatives at zero after putting \(z=\exp(x)\).
The Lean proof uses only finite coefficient sums.
[`six_eq`](../Proofs/CompassSevenFormula.lean) expands \(F\) as
\[
\begin{aligned}
 P^3 T^{r-e}
 &+P(T^{r-a}+T^{d-e}+T^{b-c})-P^2(T^{r-c}+T^{b-e})\\
 &+J(T^{r-a+c-e}+T^{r-e+d-b}).
\end{aligned}
\]
Thus \(\mu_0(F)=2,\ \mu_1(F)=5r+5a+2b-2c-5d-5e\).
Equality of \(L\) gives equality of \(a-e,d-b\) separately by
[`extremes`](../Proofs/TurnRoot.lean). Combining these equations with
the remaining first moments and the last exponent above gives
[`Reads.line`](../Proofs/CompassSevenLine.lean),
\[
  \text{unprimed}-\text{primed}=k(1,-3,3,-2,3,-3,1).
\]
The polynomial with these seven coefficients is
\((1-X)^4(1+X+X^2)\).

Assume \(k\ne0\) and now use \(r,a,\ldots,f\) for the **primed**
indices. [Second moments](../Proofs/CompassSevenPlane.lean) of
the two copies of \(F\) and of \(L\) give
\[
 -3r-4a+b+4c+2d+5k=0,\quad
 2b+4c+d-4e-3f+5k=0,\quad -a+2c-e+k=0 .
\]
Let \(x=2e-2c-k,\ y=f-d-k\). Using only the last two constraints,
[`third_delta`](../Proofs/CompassSevenCubic.lean) computes twice the
change in \(\mu_3(F(a,b,c,d,e,f))\) as
\[
 9k(10x^2+42xy+71y^2+42k^2-20).
\]
Ten times the parenthesis equals
\((10x+21y)^2+269y^2+420k^2-200>0\). This contradicts equality.
Hence all seven indices agree. The
[height action](../Proofs/TurnHeight.lean) recovers the length of any
singleton product. Appending a common padding of zeros proves the
result for shorter products as well.

## Positive words and two opposite double turns

[`free_iff_strings`](../Proofs/CompassSevenRealize.lean) proves that
freeness of the positive monoid on \(b,a^{-1}\) is equivalent to
injectivity of \(W\) on **all integer lists**.

For the forward encoding take the inverse of the positive product
in reverse order. The letters now act by \(ES\) and \(A\).
[Collect](../Proofs/CompassSevenGaps.lean) axis powers to the right,
starting at exponent 0. An \(A\) increments the exponent. An \(ES\)
records the current exponent \(i\) as an index and replaces it by
\(-i\). This follows from \(A^i ES=U_i A^{-i}\). The final result is
\(W(p) A^h\). Equality determines \(h\) by the
[drift lemma](../Proofs/TurnDrift.lean), then \(W(p)\). The list and
the final exponent reconstruct the word by taking the increments
between successive recorded values. Nielsen invariance exchanges
the roles of the letters.

Conversely, [translating all indices](../Proofs/CompassSevenTranslate.lean)
by the same integer \(k\) conjugates the product by
\(\operatorname{diag}(y,y,1)\), where \(A^k=\operatorname{diag}(x,y,1)\).
Thus for any proposed collision both lists can be made nonnegative.
All the necessary increments are now nonnegative, including the
final return to exponent zero. This realizes both lists by positive
words with the same final exponent.

Finally trim common ends of a shortest collision. If
\(W(i,p,j)=W(k,q,l)\), with \(i\ne k,\ j\ne l\), then the following
list of turns is reduced and has matrix product 1, and conversely
([`join_iff`](../Proofs/CompassSevenOpposite.lean)).
\[
    [k,i],\ \operatorname{cells}(p),\ [j,l],\
      \operatorname{cells}(\operatorname{reverse}(q)).
\]
Here `cells` makes each index a singleton. Equality forces
\(|p|=|q|\ge6\). A violation gives a nontrivial kernel braid by
`braid_of_join`.

## Checks

All fourteen new `CompassSeven…` modules passed individual Lean
checks and `leanchecker` replays. The axiom audits for the seven-index
theorem, the positive-word bound, the monoid and faithfulness
equivalences, the turn and excursion bounds and `braid_of_join`
reported only `propext`, `Classical.choice` and `Quot.sound`.
The proof involves no enumeration of candidate words.
