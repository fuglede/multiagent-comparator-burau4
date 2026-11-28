# A trace-one criterion for the folding group

Write (F=langle a,b
angle) for the free folding group. Let (iota)
be the automorphism sending each generator to its inverse while
preserving multiplication order. The [Lean criterion](../Proofs/HalfTurnTrace.lean)
reduces faithfulness to ordinary Laurent traces:
[
operatorname{Faithful}(
ho)
quadLongleftrightarrowquad
orall win F, operatorname{tr}(widehat
ho(w)S)=1
 Longrightarrow wiota(w)=1 .
]
Here (S) swaps the first two coordinates. In particular, a trace-one
word whose freely reduced spelling differs from its reversal yields
a counterexample. For a reduced word, reversal is (iota(w)^{-1}),
so the free-group test amounts to a palindrome check.

## Integral normalization

Use the columns (e_1, te_3, (1,1+t,t)^{mathsf T}) as the
intertwining frame. The determinant is (-t(1+t)), which is
nonzero in the Laurent domain. Multiplying by the adjugate and
cancelling the determinant transfers the identity matrix test
to either frame.

Put (s=t+t^{-1}), (p=s-1), (q=1-t) and
(overline q=1-t^{-1}), where the bar inverts (t).
The normalized matrices are
[
widehat A=operatorname{diag}(-t^{-1},-t,1),qquad
widehat B=SE,qquad
E=egin{pmatrix}1&0&0\0&p&soverline q\0&q&-pend{pmatrix}.
]
The identity (p^2+s qoverline q=1) gives (E^2=I).
Both generator matrices have determinant one. Each preserves
(J=operatorname{diag}(1,1,s)) under conjugate transpose.
Conjugation by (S) inverts each generator, so
(G=widehat
ho(w)S) satisfies
[
G^2=widehat
ho(wiota(w)),qquad
det G=-1,qquad G^*JG=J .
]
At (t=-1), the generators and (S) fix ((1,1,-1)^{mathsf T}).
It follows that (G
e-I). The frame and these identities are checked
in [NormalizedReflectionFrame](../Proofs/NormalizedReflectionFrame.lean).

## From trace to a kernel word

The characteristic polynomial of a determinant-minus-one
(3	imes3) matrix (G) is
[
X^3-operatorname{tr}(G)X^2-operatorname{tr}(G^{-1})X+1.
]
The diagonal entries of (G^*J=JG^{-1}) show that the inverse trace
is (overline{operatorname{tr}(G)}). Trace one therefore gives
((G^2-I)^2=0) by Cayley–Hamilton. A square-zero perturbation (I+N)
has inverse (I-N). Adding the two isometry equations gives
(N^*JN=0). Each column has zero norm. The diagonal Laurent form is
anisotropic, since any nonzero vector of zero norm can be divided
by its common power of (t-1) and evaluated at (t=1), where the form
is positive definite. Hence (N=0) and (G^2=I).
Conversely, Cayley–Hamilton for (G^2=I) gives
((1-operatorname{tr}(G))(G+I)=0). As (G
e-I), the trace is one.
The three auxiliary proofs are in [OddCharpoly](../Proofs/OddCharpoly.lean),
[LaurentNorm](../Proofs/LaurentNorm.lean), and
[MatrixAnisotropyBridge](../Proofs/MatrixAnisotropyBridge.lean).

For the faithfulness equivalence, suppose the trace test always implies
(wiota(w)=1). A word (n) in the folding kernel then satisfies
(iota(n)=n^{-1}). This also holds for each conjugate of (n) by
a free generator (x), since the kernel is normal. Expanding the two
inversions gives (x^{-1}nx=xnx^{-1}). Thus (n) commutes with
(x^2), and unique roots in the free group imply that (n) commutes
with (x). This holds for each generator, so triviality of the center
gives (n=1). The checked folding reduction then gives faithfulness
on (B_4). The converse follows from injectivity of the folding
embedding and the trace characterization of the kernel word.

## A paper constraint on reflection axes

If the odd matrix has trace one, (G^2=I) and
(I-G) has rank one over (mathbb Q(t)). Choose a primitive integral
Laurent eigenvector (v) for eigenvalue (-1), by dividing out the
gcd of its coordinates. Write (I-G=valpha). For each component
(alpha_j), all coordinates (v_ialpha_j) are in the Laurent ring
(R=mathbb Z[t,t^{-1}]). Primitivity and the UFD property of (R)
give (alpha_jin R). The isometry condition makes the eigenspaces for
opposite eigenvalues orthogonal, so
[
alpha=rac{2v^*J}{N_J(v)},qquad
N_J(v)=v^*Jv.
]
For every irreducible factor of (N_J(v)), choose a coordinate of
(overline v) coprime to that factor. The corresponding
entry of (2v^*J) proves that the factor divides (2) or (s)
and occurs to exponent at most one. The self-reciprocal norm is
therefore one of (1,2,s,2s) up to sign, since reciprocal symmetry
forces the power of (t) in the unit to vanish. Positivity at
points on the unit circle sufficiently near (1) fixes the sign
to be positive.

At (t=-1), (widehat A=I). Hence (G(-1)) is
(widehat B(-1)^jS) where (j) is the signed sum of (b).
An integral isometry (widehat B(-1)^k) conjugates this matrix to
(S) or (widehat B(-1)S) according to the parity of (j).
Their primitive integer (-1) eigenvectors have norm (2) with
respect to (J(-1)), as can be seen from ((1,-1,0)^{mathsf T})
and ((2,0,-1)^{mathsf T}). The specialization (v(-1)) is
nonzero, since vanishing would make (t+1) a common divisor.
Thus (N_J(v)(-1)=2m^2) for a nonzero integer (m), and among
(1,2,s,2s) only (2) has this property. Every primitive
Laurent reflection axis arising from a trace-one odd matrix
therefore has norm (2).

The axis argument is a paper deduction. Analysing trace-one matrices
using their axes still requires deciding when a free-group lift
satisfies (wiota(w)=1). A classification of matrices up to
conjugacy alone leaves this word-level condition open.
