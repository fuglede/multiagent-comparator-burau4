# Uniform norm rigidity when all three overlap blocks are separated

For the [seven-gap three/two overlap](fold-seven-gap-three-two-finite-search.md) \(w=\Delta z^{-c}+d\Delta z^r-d^2\),
set \(F=(z-1)^2w\). Ignoring the translations of the three
blocks, their ordinary coefficient polynomials are
\[
 C=-(z^3-1)^2,\quad D=-(z^2-1)^2(z^2+1),\quad
 E=-\Phi_3 D.
\]
They are distinct up to signed monomials, all have only roots of
unity, and their coefficient square sums are \(6,4,10\).
The block supports before centering are
\([-2,4],[-c-2,-c+4],[r-3,r+5]\).
Suppose the distance between every pair of these three intervals
is at least \(573440\). Then the nonreciprocal part of \(w\) has
either no irreducible factors or one such factor occurring once.

## Recover the outer blocks of any same-norm polynomial

Normalize \(F\) to have support endpoints \(0,N\). In their
actual order write it as \(F=V+z^u M+z^N\bar U\),
where the outer blocks are \(U,V\) after reversing the
right block, and the ordinary middle block is \(M\).
The blocks are reciprocal as ordinary polynomials.
The coefficient square sum is 20. Any same-norm polynomial
can be normalized with support endpoints \(0,N\) and leading
coefficient one. Split it halfway as \(Y=B+z^N\bar A\),
assigning a possible central coefficient to either half.
The low coefficients of \(z^N Y\bar Y\) come from \(AB\).
For \(F\), before the first \(573440\) coefficients, the
only contributing pairs of exponents are from the two outer
blocks, hence \(AB\equiv UV\bmod z^{573440}\).
Indeed all other differences have magnitude at most \(N-573440\).
The halves have room for this congruence because \(N\ge 2\cdot573440\).

For each ordered choice of distinct outer blocks, exact paired
prefix enumeration at length eighteen shows that the endpoints
of \(Y\) use weight at least eight in those prefixes. This
uses only \(AB\equiv UV\bmod z^{18}\), the endpoint signs and
the budget 20. Thus beyond them there are at most twelve
nonzero coefficients across \(A,B\). Of the thirteen pairwise
disjoint degree intervals
\[
 [70\cdot2^j,140\cdot2^j),\qquad j=0,\ldots,12,
\]
one is empty in both \(A,B\). The upper endpoint of the final
interval is \(573440\). Write the empty interval as \([\ell,2\ell)\),
and let \(a,b\) be the prefixes of \(A,B\) below \(\ell\).
The congruence through \(2\ell-1\) is \(ab\equiv UV\), and the
left product has degree at most \(2\ell-2\). The right product
has degree at most sixteen. Thus \(ab=UV\) exactly.

The remaining, unassigned coefficients of \(Y\) form a polynomial
\(T\) supported in \([2\ell,N-2\ell]\). The degree of each known
outer prefix is at most sixteen, since their product is \(UV\).
Their support is at least \(2\ell-16>120\) away from \(T\).
The outer prefixes are also separated from each other by more
than 120. Hence through lag 120 the polynomial
\[
 N(U)+N(V)+N(M)-N(a)-N(b)
\]
must agree with \(N(T)\). The first \(K\) such lags of \(N(T)\)
give a [positive semidefinite Toeplitz matrix](fold-seven-gap-three-two-small-end-differences.md#a-norm-prefix-with-an-autocorrelation-test).
The exact checker enumerates all normalized factorizations
\(ab=UV\) with combined weight at most 20. Every choice
other than the original or the swap has a failing Toeplitz
matrix of size at most 48. Thus the outer blocks of \(Y\)
are those of \(F\) or its reversal, with possible overall sign.
By making that same normalization first, assume the outer blocks
match.

## Recover the middle block from its short autocorrelations

For the known middle block \(M\) the unknown \(T\) has the
same nonnegative lags as \(N(M)\) through lag 120, including
its coefficient square sum. We show that this forces \(T\)
to be a signed translate of \(M\).

If \(M=C\), the energy is six. The possibilities for absolute
coefficients of \(T\) are six ones, or one two and two ones.
In the first case lag three has value \(-4\), so at least four
pairs of nonzero positions have distance three. Chains joining
positions of distance three give at most two connected
components. In the second case there are at most three
components even with no edges. In either case the total
span of the components is at most 15, since each edge of the
chains contributes three and at most five edges occur.

If \(M=D\), the energy is four. The one coefficient of size
two contributes no nonconstant lag, and the other case has
four coefficients of size one. Lag four has value \(-2\),
so chains joining positions of distance four give at most
two components. Their spans sum to at most twelve.

If \(M=E\), the energy is ten and lag one has value six.
The two size patterns with at most four coefficients already
give at most four components. A size-two coefficient and six
size-one coefficients give at least four adjacency edges,
since at most two edges have weight two and all others
have weight one. Ten size-one coefficients give at least
six adjacency edges. In both cases the consecutive chains
give at most four components. Their total span is at most nine.

Merge any overlapping component intervals. This keeps at most
four groups whose disjoint intervals have total span at most 15.
Start with a bound \(B=15\). If two adjacent intervals have
distance at most \(B\), merge them and replace \(B\) by \(2B\);
the sum of spans remains bounded by the new value. At most
three merges are possible. Thus we end with \(B\le120\),
group spans at most \(B\) and distances between groups greater
than \(B\). If \(T_i\) is the polynomial within a group, it
follows from the lags through \(B\) that
\(\sum_i N(T_i)=N(M)\) identically: cross terms do not affect
those lags and every summand in the identity has support inside
\([-B,B]\).

At any root of \(M\) every \(N(T_i)\) is a nonnegative squared
modulus on the unit circle. Evaluate locally along that circle.
The smallest vanishing order of the \(T_i\)'s, doubled, is the
order of the sum, since the leading coefficients of the squared
moduli are positive. Thus each \(T_i\) vanishes to at least the
multiplicity of the root of \(M\). All roots of \(M\) are on
the unit circle, and \(M\) is monic up to sign. Each \(T_i\) is
therefore divisible by \(M\) over integral Laurent polynomials.
Now \(\sum_i N(T_i/M)=1\); the constant coefficient is the sum
of the squares of their coefficients. Exactly one coefficient
is nonzero and is a sign. This proves \(T=\epsilon z^v M\).

## Pin the middle position

The positive-lag cross terms of the middle with the outer blocks
give an exact equation
\[
 \epsilon z^v a+\epsilon z^{N-v}b=z^u a+z^{N-u}b,\quad
 a=M\bar V,\quad b=\bar U\bar M .
\]
Both translated terms on each side have only positive exponents
by the known separation from their outer blocks. Their oppositely
oriented conjugates have only negative exponents. The self
norms and the outer-outer cross terms already agree. Factor
the difference of these two sums as
\[
 (\epsilon z^v-z^u)(a-\epsilon z^{N-u-v} b)=0 .
\]
The blocks \(U,V\) are distinct up to signed monomials and \(M\)
is reciprocal up to a Laurent unit, so \(a,b\) are not associated
by a signed monomial. It follows that the first factor vanishes,
so \(v=u,\epsilon=1\). Every polynomial with \(F\)'s norm is thus
a signed translate of \(F\) or its reversal.

Reversing one factor of a splitting with two nonreciprocal
irreducibles would supply another same-norm polynomial, as
in the finite phase-line proof. Thus the stated bound on the
nonreciprocal part follows. In phase coordinates it suffices
that \(\min(|r|,|c|,|r+c|)\ge573447\).
Noncyclotomic reciprocal factors use the [separate reciprocal bound](fold-seven-gap-three-two-reciprocal-bound.md) or an additional exclusion. For example, combining their
bound with this result excludes all pairs satisfying the
displayed minimum AND \(\max(|r|,|c|)\ge2^{40}\).

The proof is a paper argument with exact outer-prefix and
Toeplitz controls outside Lean. Run the check from the
repository root.

    python3 -B notes/fold-seven-gap-three-two-separated-blocks/check.py
