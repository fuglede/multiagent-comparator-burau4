# A trace-one criterion for the folding group

Write \(F=\langle a,b\rangle\) for the free folding group. Let \(\iota\)
send each generator to its inverse while preserving multiplication order.
The [Lean criterion](../Proofs/HalfTurnTrace.lean) gives
\[
\operatorname{Faithful}(\rho)
\quad\Longleftrightarrow\quad
\forall w\in F,\ \operatorname{tr}(\widehat\rho(w)S)=1
\ \Longrightarrow\ w\iota(w)=1 .
\]
Here \(S\) swaps the first two coordinates. The reversal of a freely
reduced spelling \(w\) represents \(\iota(w)^{-1}\), so the free-group
identity on the right is a palindrome test.

## Integral normalization

Use the columns \(e_1,\ te_3,\ (1,1+t,t)^{\mathsf T}\) as the
intertwining frame. The determinant \(-t(1+t)\) is nonzero in the
Laurent domain. Multiplication by the adjugate and cancellation of the
determinant transfer the identity matrix test between frames.

Put \(s=t+t^{-1}\), \(p=s-1\), \(q=1-t\), and \(\overline q=1-t^{-1}\),
where the bar inverts \(t\). The normalized matrices are
\[
\widehat A=\operatorname{diag}(-t^{-1},-t,1),\qquad
\widehat B=SE,\qquad
E=\begin{pmatrix}1&0&0\\0&p&s\overline q\\0&q&-p\end{pmatrix}.
\]
The identity \(p^2+s q\overline q=1\) gives \(E^2=I\).
Both generator matrices have determinant one and preserve
\(J=\operatorname{diag}(1,1,s)\) under conjugate transpose.
Conjugation by \(S\) inverts each generator, so \(G=\widehat\rho(w)S\)
satisfies
\[
G^2=\widehat\rho(w\iota(w)),\qquad
\det G=-1,\qquad G^*JG=J .
\]
At \(t=-1\), both generators and \(S\) fix \((1,1,-1)^{\mathsf T}\).
It follows that \(G\ne-I\). These identities are checked in
[NormalizedReflectionFrame](../Proofs/NormalizedReflectionFrame.lean).

## From trace to a kernel word

The characteristic polynomial of a determinant-minus-one
\(3\times3\) matrix \(G\) is
\[
X^3-\operatorname{tr}(G)X^2-\operatorname{tr}(G^{-1})X+1.
\]
The diagonal entries of \(G^*J=JG^{-1}\) give inverse trace
\(\overline{\operatorname{tr}(G)}\). Trace one therefore gives
\((G^2-I)^2=0\) by Cayley–Hamilton. A square-zero perturbation \(I+N\)
has inverse \(I-N\). Adding the two isometry equations gives
\(N^*JN=0\), so each column has zero norm. The diagonal Laurent form
is anisotropic. Any nonzero vector of zero norm can be divided by
its common power of \(t-1\) and evaluated at \(t=1\), where the form
is positive definite. Hence \(N=0\) and \(G^2=I\).
Conversely, Cayley–Hamilton for \(G^2=I\) gives
\((1-\operatorname{tr}(G))(G+I)=0\). As \(G\ne-I\), the trace is one.
The auxiliary proofs are in [OddCharpoly](../Proofs/OddCharpoly.lean),
[LaurentNorm](../Proofs/LaurentNorm.lean), and
[MatrixAnisotropyBridge](../Proofs/MatrixAnisotropyBridge.lean).

Suppose the trace test always implies \(w\iota(w)=1\). A word \(n\)
in the folding kernel then satisfies \(\iota(n)=n^{-1}\).
The same equation holds for the conjugates of \(n\) by the two free
generators. Expanding these equations gives
\(x^{-1}nx=xnx^{-1}\) for each generator \(x\).
Thus \(n\) commutes with \(x^2\), and unique roots in the free group
imply it commutes with \(x\). The center is trivial, so \(n=1\).
The checked folding reduction gives faithfulness on \(B_4\).
The converse follows from injectivity of the folding embedding.

## The sixth lower central subgroup

The [Lean parity argument](../Proofs/HalfTurnParity.lean) shows that
\(\iota\) acts by \((-1)^j\) on each graded bracket quotient
\(\gamma_j(F)/\gamma_{j+1}(F)\). The first case is abelianization.
Each successive case uses bilinearity of the commutator in the
graded quotient. In the proof, the commutators with a fixed element
of \(\gamma_j\) form a homomorphism to the center modulo
\(\gamma_{j+2}\). This homomorphism factors through abelianization.

Put \(u=w\iota(w)\). Then \(\iota(u)=w^{-1}uw\).
If \(u\) belongs to \(\gamma_j\), conjugacy makes its class fixed
by \(\iota\). For odd \(j\) the class consequently has square one.
The integral Burau kernel lies in \(\gamma_5\), and its degree-five
classes are in the image of an injected integral coordinate group.
That image has no nonidentity element of order two. Hence every
trace-one half-turn square lies in \(\gamma_6\).
The theorem `faithful_iff_trace_one_sixth` restricts the faithfulness
test to precisely this subgroup.

## A paper constraint on reflection axes

If the odd matrix \(G\) has trace one, \(I-G\) has rank one
over \(\mathbb Q(t)\). Choose a primitive integral Laurent
eigenvector \(v\) for eigenvalue \(-1\) by dividing out the gcd
of its coordinates. Write \(I-G=v\alpha\). For each \(\alpha_j\),
all products \(v_i\alpha_j\) are in \(R=\mathbb Z[t,t^{-1}]\).
Primitivity and unique factorization give \(\alpha_j\in R\).
The isometry condition makes the opposite eigenspaces orthogonal,
so
\[
\alpha=\frac{2v^*J}{N_J(v)},\qquad N_J(v)=v^*Jv .
\]
For every irreducible factor of \(N_J(v)\), choose a coordinate
of \(\overline v\) coprime to that factor. The corresponding
entry of \(2v^*J\) shows that this factor divides \(2\) or
\(s=t^{-1}(t^2+1)\). These are distinct irreducibles of \(R\),
and the same argument bounds the valuation at each by one.
Thus \(N_J(v)\) is associated to \(1,2,s,\) or \(2s\).
Reciprocal symmetry makes the unit a sign. Positivity on the
unit circle sufficiently near \(1\) makes that sign positive.

At \(t=-1\), \(\widehat A=I\) and
\(G(-1)=\widehat B(-1)^jS\), where \(j\) is the signed sum of \(b\).
Conjugating by an integer isometry \(\widehat B(-1)^k\) changes
the exponent by an even integer, so the matrix is conjugate to
\(S\) or \(\widehat B(-1)S\). These have primitive integer negative
axes \((1,-1,0)^{\mathsf T}\) and \((2,0,-1)^{\mathsf T}\),
each of norm \(2\) for \(J(-1)\). The vector \(v(-1)\) is nonzero,
since vanishing would make \(t+1\) a common divisor. It is an
integer multiple of the corresponding primitive axis after
conjugation. Thus \(N_J(v)(-1)=2m^2\) for a nonzero integer \(m\).
Among \(1,2,s,2s\), only \(2\) has this property. Every primitive
Laurent reflection axis of a trace-one odd matrix has norm \(2\).

The axis constraint is a paper deduction. Using it to decide
faithfulness requires determining when the free-group lift
satisfies \(w\iota(w)=1\).
