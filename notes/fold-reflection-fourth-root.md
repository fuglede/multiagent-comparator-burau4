# Affine specialization of reflection squares at \(t=i\)

At \(t=i\) the normalized Squier form has diagonal
\((1,1,0)\). Write each specialized reflection as
\[
\begin{pmatrix}Q&0\\ (1-i)v&1\end{pmatrix}
\qquad(Q\in\operatorname{GL}_2(\mathbb Z[i]),\
v\in\mathbb Z[i]^{1\times2}).
\]
In the \(0,1,2\) color convention the pairs \((Q,v)\) are
\[
\left(\begin{pmatrix}0&1\\1&0\end{pmatrix},0\right),\quad
\left(\begin{pmatrix}0&i\\-i&0\end{pmatrix},0\right),\quad
\left(\begin{pmatrix}1&0\\0&-1\end{pmatrix},(0,1)\right).
\]
Multiplication gives
\((Q,v)(R,w)=(QR,vR+w)\). For an odd reflection list
a necessary condition for its integral square to be the identity is
\[
Q^2=I,\qquad v(Q+I)=0.
\]
The second equation follows after canceling \(1-i\).
It records a translation of the specialized affine matrix.
The affine multiplication and the necessary condition have
a Lean proof using the actual bottom row \((1-i)v\).
[Lean specialization](../Proofs/ReflectionFourthRoot.lean)

## The linear part from the height data

Write the odd word as \(V S\), where \(S\) is color zero.
The specialized top blocks \(A,B\) of the folding generators
are \(\operatorname{diag}(i,-i)\) and
\(\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\).
They satisfy \(BA=-AB\) and \(A^2=B^2=-I\).
If \(V\) has exponent sums \(X,Y\) and first signed height
moment \(F=\sum y\,dx\), moving all \(B\)'s to the right gives
\[
Q=(-1)^F A^X B^Y S_2,\qquad
S_2=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]
This includes signed exponents since commuting inverses
has the same parity rule. In particular \(Q^2=(-1)^{XY}I\).
When \(Y\) is odd, \(Q^2=I\) requires \(X\) even.
If the centered linear moment \(2F-XY\) also vanishes,
then \(F\equiv X/2\pmod2\), so \(Q=B^Y S_2\).
The plus axis for the translation test is coordinate one
at \(Y=1\bmod4\) and coordinate zero at \(Y=3\bmod4\).

For a split \(G=G_LG_R\), write the two affine pairs as
\((Q_L,v_L),(Q_R,v_R)\). The translation in the square is
\[
(v_LQ_R+v_R)(Q+I)
=(v_LQ_L^{-1}+v_R)(Q+I)
\quad\text{when }Q^2=I .
\]
Thus for the odd-height case the equality is between the
selected Gaussian coordinates of two independently
computed half-words. The selected coordinate is determined
by the final height modulo four.

## The trace derivative at the fourth root

Let \(G(t)\) denote the original normalized Laurent matrix
of an odd word and \(T(t)=\operatorname{tr}G(t)\).
If \(Q^2=I\) at \(i\), then \(T(i)=1\) and
\[
\operatorname{Re} T'(i)=-\|v(Q+I)\|^2.
\]
Here the derivative is with respect to \(t\), and the
norm is the sum of the two squared complex magnitudes.

For a proof vary \(t\) on the upper unit circle with
\(s=t+t^{-1}\) approaching zero from above. Put \(U=G^2\)
and write \(U=\left(\begin{smallmatrix}L&b\\c&d\end{smallmatrix}\right)\).
At \(s=0\), \(L=I\), \(b=0\), \(d=1\), and
\(c=c_0=(1-i)v(Q+I)\).
Preservation of \(\operatorname{diag}(I_2,s)\) gives
\(L^*b+sc^*d=0\), hence \(b=-s c_0^*+O(s^2)\).
After making the positive Hermitian form the identity,
the squared matrix norm of \(U-I\) is
\[
\|L-I\|^2+\|d-1\|^2+s^{-1}\|b\|^2+s\|c\|^2
=2s\|c_0\|^2+O(s^2).
\]
Since \(U\) is unitary for that form, this norm also equals
\(6-2\operatorname{Re}\operatorname{tr}U\).
The determinant of \(G\) is minus one, so the trace of its
adjugate is \(-\overline{T(t)}\) on the unit circle.
Therefore \(\operatorname{tr}U=T^2+2\overline{T}\).
At \(T(i)=1\) its real derivative with respect to \(s\)
is four times that of \(\operatorname{Re}T\).
Finally \(dt/ds=1/2\) at \(i\), giving the formula since
\(|1-i|^2=2\).

## Exact replay

The replay checks 906 cyclically reduced reflection lists through
length eleven against direct Laurent evaluation and original
Artin squares. It checks the height formula and the affine product
at every split. Exactly 106 of these squares specialize to identity.

Two 39-letter examples pass the centered linear and cubic tests,
both tests at one, and the four sixth-root residue tests.
Their traces specialize to one at \(i\), and their derivatives are
\(-64+32i\) and \(-32+16i\), respectively. The translation test
therefore eliminates both. A shorter fixture passes the affine test
and has derivative \(-8i\). This confirms that the imaginary
derivative can impose a further condition.
The earlier tests can be replayed with the verifier on the
proposal branch for task `fold-odd-reflection-61`.

~~~sh
lake build Proofs.ReflectionFourthRoot
(ulimit -s unlimited && lake env leanchecker Proofs.ReflectionFourthRoot)
python3 -B notes/fold-reflection-fourth-root.py
~~~

The derivative and height arguments are paper deductions.
The replay uses integer Gaussian arithmetic, with no numeric
root approximations.
