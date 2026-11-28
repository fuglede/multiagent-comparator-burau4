# Low diagonal degrees for even reflection gap counts

Assume an even-gap odd reflection product has involutive Laurent
image. Use the [four-gap normalization](fold-four-reflection-gaps.md) for any even number of gaps
and rotate to write \(G=\prod_{j=0}^{n-1}K_jS\), with each arc having
first-line character one. Write \(z=-t\), \(u=z+z^{-1}\), and
\(J=\operatorname{diag}(1,1,-u)\). Let \(M=I-G\), and define \(E\)
as the upper Laurent degree of the diagonal difference \(M_{11}\)
when nonzero and as zero when \(M_{11}=0\). The matrix \(M\) is
\(J\)-self-adjoint and rank one.

The first diagonal \(M_{11}\) is an integer Laurent polynomial
invariant under \(z\mapsto z^{-1}\). It is uniquely an integer
polynomial in \(u\), because
\(z^j+z^{-j}=u(z^{j-1}+z^{1-j})-(z^{j-2}+z^{2-j})\).
Its usual degree in \(u\) equals its upper Laurent degree. At
\(z=-1\) the normalized arcs have first and second diagonal
entries one and no off-diagonal entries, and the product has an even
number of swaps and an odd number of occurrences of the distinguished
reflection. Thus \(G(-1)=\operatorname{diag}(1,1,-1)\).
In particular, \(M_{11}(-2)=0\) in \(u\). Write
\[
 M_{11}(u)=(u+2)Q(u),\qquad Q\in\mathbb Z[u].
\]

## Three values of \(Q\) and positivity

At \(z=i\) the \(T\) plane entry in row one and column two is zero,
and its first diagonal entry in that plane is \(-1\). The normalized
\(K_j\) therefore acts triangularly on the plane with that diagonal
entry \((-1)^{r_j}\), where \(r_j\) counts the \(T\)'s in the arc.
Consequently \((G(i))_{11}=(-1)^{r_1+r_3+\cdots+r_{n-1}}\).
Writing \(\gamma\in\{0,1\}\) for this sum modulo two gives
\(Q(0)=\gamma\).

At \(z=1\) every \(A\)-power is identity. The product is a word
in the two specialized involutions \(S,T\), with an even count of
\(S\)'s and an odd count of \(T\)'s. Delete equal adjacent letters
and conjugate away equal endpoints in the remaining alternating
word. It becomes a single \(T\), as the parity of each count is
invariant under these operations. Thus \(G(1)\) is an integral
conjugate of \(T(1)\), where the argument here denotes the
\(z\) variable. Its negative eigenspace is spanned by the integral
conjugate of \((0,2,-1)^{\mathsf T}\). That vector has norm two
for \(J=\operatorname{diag}(1,1,-2)\). Its first two coordinates
are even, because both \(S\) and \(T(1)\) preserve this condition.
If its first coordinate is \(2k\), then \(M_{11}(2)=4k^2\) in
\(u\), so \(Q(2)=k^2\).

Let \(\delta\) be the Laurent derivative of \(M_{31}\) at \(z=-1\),
an integer. Rank one gives \(M_{11}M_{33}=M_{13}M_{31}\),
and self-adjointness gives \(M_{13}=(-u)\overline{M_{31}}\).
Since \(M_{33}(-1)=2\) in \(z\), and \(M_{31}(-1)=0\), the
coefficient of \((z+1)^2\) in \(M_{11}\) is \(-\delta^2\).
Here the derivative of \(z^{-1}\) at \(-1\) is \(-1\).
As \(u+2=(z+1)^2/z\), this gives \(Q(-2)=\delta^2\).

For \(-2<u<0\) take \(z\) on the unit circle with this value of
\(u\). Then \(J\) is positive definite and \(M\) is twice the
orthogonal projection onto the negative eigenline. In particular
\(M_{11}(u)\ge0\) and \(Q(u)\ge0\) on \([-2,0]\), including the
endpoints by continuity.

For \(0<u\le2\), take \(z=e^{i\theta}\) on the connected arc
\(0\le\theta<\pi/2\). The restricted form on the negative eigenline
is nondegenerate, since \(J\) is nonsingular and the two eigenspaces
are orthogonal. At these specializations, if \(v\) spans the
negative line then
\[
 JM=\frac{2Jv v^*J}{v^*Jv}.
\]
The trace of this Hermitian matrix is continuous and nonzero on
the arc, as it is \(2\|Jv\|^2/(v^*Jv)\). At \(z=1\) the
negative line has positive norm by the integral conjugation
argument. Thus the trace and \(v^*Jv\) are positive throughout
the arc. It follows that \(M_{11}=2|v_1|^2/(v^*Jv)\ge0\)
there as well. Hence \(Q\) is nonnegative on all of \([-2,2]\).
In particular \(\gamma=0\) implies \(Q'(0)=0\) and \(u^2\mid Q\).

At \(u=-1\) take \(z\) to be a primitive cube root. Then \(s=1\)
and the diagonal entries of the \(T\) plane block vanish.
Thus \(T\) is monomial and its permutation swaps the two plane
coordinates. Each \(A\)-power is diagonal and \(S\) swaps the first
two coordinates. Since the total number of distinguished reflections
and swaps is odd, the permutation of \(G\) is odd. It is a
transposition. The two moved coordinates contribute zero to the
trace, so the remaining diagonal entry is one. It follows that
\(M_{11}(-1)=Q(-1)\) is zero if the permutation fixes \(e_1\),
and one otherwise.

## Diagonal degree consequences

If \(E=1\), the nonzero constant \(Q\) must equal \(1\), so
\(\gamma=1\) and \(k^2=\delta^2=1\).

If \(E=2\), a linear \(Q\) satisfies \(k^2+\delta^2=2\gamma\).
For \(\gamma=0\) both squares are zero. For \(\gamma=1\) both
squares are one. In either case \(Q(2)=Q(-2)\), so it is
constant, contradicting \(E=2\). Thus every even-gap involution
excludes degree two at every rotation.

If \(E=3\), write \(Q(u)=a u^2+b u+\gamma\). Then
\[
 8a=k^2+\delta^2-2\gamma,\qquad
 4b=k^2-\delta^2 .
\]
When \(\gamma=0\) the first numerator is nonnegative. When
\(\gamma=1\), \(k,\delta\) are odd since \(Q(\pm2)\equiv Q(0)\)
modulo two, giving nonnegativity again. As \(a\ne0\), the upper
coefficient of \(M_{11}\) is \(a>0\), and that of \(G_{11}\)
at this degree is negative.

For \(\gamma=0\), divisibility by \(u^2\) gives \(b=0\)
and \(k^2=\delta^2\). Both integers are even since
\(Q(\pm2)\equiv Q(0)\) modulo two. Thus
\(Q(u)=(k/2)^2u^2\) in this case.

For \(\gamma=1\), both absolute values are odd. If they are
equal, \(Q(u)=1+(k^2-1)u^2/4\). If they differ, the
minimum of \(Q\) is at \(u=-b/(2a)\) strictly within
\([-2,2]\), because \(|k^2-\delta^2|<2(k^2+\delta^2-2)\).
Its value is nonnegative only if
\[
 (k^2-\delta^2)^2\le 8(k^2+\delta^2-2).
\]
The difference factors as
\[
 ((|k|-|\delta|)^2-4)((|k|+|\delta|)^2-4).
\]
Since the sum is greater than two and the difference is a
nonzero even integer, the absolute values differ by exactly two.
Equality in the displayed inequality makes \(Q\) the perfect
square \((1+(b/2)u)^2\). Here \(b/2\) is integral because
\(k,\delta\) are odd with absolute values differing by two.
Thus once \(k\) is known, at most three values of \(\delta^2\)
can occur in degree three.

The cube-root test reduces these possibilities further.
For \(\gamma=0\), the positive integer coefficient of
\(Q(u)=(k/2)^2u^2\) must be one, since \(Q(-1)\) is zero or one.
For \(\gamma=1\), the equal-square case has \(Q(-1)>1\) and is
excluded. In the other case write \(Q(u)=(1+m u)^2\) with
nonzero integer \(m\). The condition \((1-m)^2\in\{0,1\}\)
gives \(m=1\) or \(m=2\). The resulting necessary list is
\[
 Q(u)\in\{u^2,(u+1)^2,(1+2u)^2\}.
\]
The middle polynomial corresponds to the specialized permutation
fixing \(e_1\). The other two require it to move that coordinate.

## Computing the two square inputs

At \(z=1\), multiply \(S\) and \(T(1)\) using the parity of
each \(r_j\). Then \(k^2=(1-G_{11}(1))/4\) with this argument
in \(z\). At \(z=-1\) write \(\epsilon_j=(-1)^{r_j}\), and
let \(c_j\) be the \((3,2)\) entry of \(K_j\). A one-factor
derivative in the normalized product gives
\[
 \delta=-\sum_{\substack{0\le j<n\\j\text{ odd}}}
           \left(\prod_{0\le k<j}\epsilon_k\right)c_j'(-1).
\]
Only those turns can move from row three to column one
because the remaining swaps alternate the two first states.
If the arc uses exterior powers \(m_0,m_{r_j}\) and interior
powers \(m_1,\ldots,m_{r_j-1}\), the plane derivative is
\[
 c_j'(-1)=\sum_{\ell=1}^{r_j}(-1)^{\,\ell-1+\sum_{v=\ell}^{r_j}m_v}.
\]
The derivative of \(T_{32}=1+z\) is one, and every other
factor on each of these paths uses its specialized diagonal
entry. In particular \(|\delta|\le\sum_{j\ {\rm odd}}r_j\)
and \(\delta\equiv \gamma\pmod 2\).

The arguments are general even-gap statements conditional on an
involution. They can be added to a larger support model without
changing the six-gap proof.


## Replay

Run `python3 notes/fold-even-gap-low-degree/check_low_degree.py` from the repository root. The exact arithmetic
checks 2,730 specialized parity patterns and 1,454 Laurent
derivative rotations, also checking the permutation at the cube root.\nFour involutive controls have diagonal
degrees zero, one and three, including degree-three controls for
both values of the middle specialization. The controls check
coefficients. The general conclusions above are paper deductions.
