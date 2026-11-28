# The outer pairing with one vertex-group pivot

Let \(F=F(a,b)\) be the free folding group in the challenge basis,
\(c=b^{-1}ab\), and \(H=\langle a,c\rangle\). Write \(W(w)\) for the
folding matrix and \(P_j(w)=e_1^{\mathsf T}J W(w)e_j\) for the Squier
pairing. This note classifies every two-run word with one arbitrary
vertex-group pivot. [Outer-pairing criterion](fold-outer-pairing.md)

## Reduction to stable length

The HNN presentation of \(F\) has vertex group \(H\) and relation
\(b^{-1}ab=c\). Alternating nonzero powers of \(a,c\) expand to
nonempty reduced words, so \(H\) is free on these generators.
The shear \(\tau(a)=a,\tau(b)=a^{-1}b\) fixes \(c\) as well as \(a\).
In its mapping torus take \(s_0xs_0^{-1}=\tau(x)\). It is an HNN
extension of \(H\times\langle s_0\rangle\), with associated subgroups
\(\langle a,s_0\rangle\), \(\langle c,s_0\rangle\) and isomorphism
\((k,\ell)\mapsto(k-\ell,\ell)\). Indeed the associated relations
are \(b^{-1}ab=c\) and \(b^{-1}as_0b=s_0\), and eliminating \(c\)
recovers the mapping-torus presentation. The ambient stable-letter
normal form lifts the one in \(F\) because the associated subgroups
intersect \(F\) in their respective cyclic subgroups.

Start with a reduced expression \(x=h_0b^{\epsilon_1}h_1\cdots b^{\epsilon_n}h_n\). Its last \(H\)-factor commutes with \(s_0\), and the innermost conjugation by \(b^{\epsilon_n}\) produces \(a s_0\) or \(c^{-1}s_0\). When \(n\ge2\), a same-sign next pinch would put an \(H\)-conjugate of one generator into the cyclic subgroup of the other, contradicting abelianization in \(H\). An opposite-sign next pinch would force the conjugated power to have its original exponent, then put \(h_{n-1}\) in the cyclic centralizer of that generator. This contradicts the original reduced expression. Thus the doubled expression reduces to stable length \(2(n-1)>0\) in the mapping torus. At \(n=1\) the \(H\)-coordinate is a conjugate of \(a\) or \(c^{-1}\), and at \(n=0\) the conjugate equals \(s_0\). This proves \(\operatorname{Fix}(\tau)=H\). For any \(x\in F\),
write \(x s_0 x^{-1}=d s_0\). Its commutation with \(s_0\) is equivalent
to \(\tau(d)=d\), which is equivalent to \(d\in H\). Thus the first
candidate is trivial exactly at stable length at most one.

The first pairing is nonzero on \(H\). An element of \(H\) fixes the
shear, so its matrix commutes with the first reflection and acts by
unit scalars on the first axis and the associated covector. Since
\(P_1(1)=-1-t\), this proves the claim. The first pairing vanishes
on \(HbH\) because \(W(b)e_1=t e_3\). It vanishes on \(Hb^{-1}H\)
by the Squier form identity \(P_1(b^{-1})=t\overline{P_1(b)}\).
These are therefore exactly the double cosets giving an orthogonal
first pairing with a trivial candidate.

The matrix calculation \(W(b)e_1=t e_3\) is checked in
`check_transfer.py`. Rearranging \(\tau(b)=a^{-1}b\) gives
\(b\sigma_1b^{-1}=a\sigma_1=\sigma_3\), with folding maps understood.
Therefore \(P_1(wb)=tP_3(w)\) with the same transported braid. The
stable-length-one double cosets translate to \(HK\cup Hb^{-2}K\),
where \(K=bHb^{-1}\). The third-pairing equivalence makes exclusion of
additional orthogonal chords sufficient for faithfulness. The free
checker replays 236,194 classifications through folding radius 10
and direct Laurent comparisons through radius 7.

## Complete arbitrary-H one-pivot classification

The radial method proves the following paper result for every \(h\in H\) and \(n\ge0\):
\[
 P_1(b^{-n}h b^{n+1})=0\quad\Longleftrightarrow\quad
 \begin{cases}
  \text{always},&n=0,\\
  h\in\langle a\rangle,&n=1,\\
  h=1,&n\ge2.
 \end{cases}
\]
In particular a word formed from two nonempty stable-letter runs and one vertex-group element cannot be an orthogonal chord when its stable length exceeds one. The endpoints can have arbitrary extra \(H\) factors, which scale the pairing by units.

### Radial coefficients and reflection

Write \(u=t^{-1}\), \(s=t+t^{-1}\), \(p=s-1\), \(q=1-t\) in the integral frame. The stable matrix is
\[
 B=\begin{pmatrix}0&p&s\bar q\\1&0&0\\0&q&-p\end{pmatrix}.
\]
Write \(B=SR\), where \(S\) swaps the first two coordinates and
\(R=\operatorname{diag}(1,E)\) with
\[
E=\begin{pmatrix}p&s\bar q\\q&-p\end{pmatrix}.
\]
Both preserve the normalized Hermitian form and square to the identity. Thus \(RBR=B^{-1}\). In the integral frame \(A=\operatorname{diag}(-u,-t,1)\) and \(C=B^{-1}AB\). Direct multiplication gives \(RAR=C^{-1}\); the induced involution sends \(C\) to \(A^{-1}\) and preserves the vertex group. Since \(R e_1=e_1\), reflection preserves the normalized first pairing. Inversion conjugates the pairing. These operations carry every two-run placement with signed \(b\)-sum \(\pm1\) to \(b^{-n}h b^{n+1}\). The other signed sums are excluded by \(x(w)(-1)=1-\mathrm{bexp}(w)^2\). For this last identity the vertex operators specialize to identity and \(B(-1)=I+T\) with \(T^3=0\), \((Te_1)_1=-1\) and \((T^2e_1)_1=-2\), so the binomial formula applies to all integer powers.

Set \(\lambda=-t\), \([n]_\lambda=(1-\lambda^n)/(1-\lambda)\), and write \(B^k e_1=(x_k,u_k)\) in the root line and plane. The characteristic polynomial of \(B\) is \((X-1)(X^2+sX+1)\), by its trace \(1-s\), determinant one, and conjugacy to its inverse. Its first-coordinate recurrence, with \(x_0=1,x_1=0,x_2=p\), gives
\[
 x_k=\frac{s+\lambda^k+\lambda^{-k}}{s+2}=1-N([k]_\lambda).
\]
The plane first coordinate of \(u_k\) is \(x_{k-1}\) for \(k\ge1\), by the second row of \(B\). If \(T_k=\lambda^k+\lambda^{-k}\), the adjacent Chebyshev identity is
\[
 T_k^2+T_{k+1}^2+s T_kT_{k+1}=4-s^2.
\]
It follows by expanding \(T_k,T_{k+1}\) and \(\lambda+\lambda^{-1}=-s\). Substitution into the expression for \(x_k\) gives
\[
 \frac{1-x_k^2-x_{k+1}^2}{s}=N([k]_\lambda[k+1]_\lambda).
\]

### Rigidity of a zero when n is at least three

The vertex operator of \(h\) has block components \(\chi(h)\) on the root line and \(H_2(h)\) on the plane, with \(\chi(h)\) a signed monomial. If the pairing at \(b^{-n}h b^{n+1}\) vanishes, set \(V=\chi(h)^{-1}H_2(h)u_{n+1}\). Then
\[
 h_2(u_n,V)=-x_n x_{n+1},\qquad N_2(V)=N_2(u_{n+1}),
\]
where \(h_2\) is the plane form \(\operatorname{diag}(1,s)\). The Gram determinant gives \(N(\det(u_n,V))=N([n]_\lambda[n+1]_\lambda)\). Every nonunit factor of \(G=[n]_\lambda[n+1]_\lambda\) is a cyclotomic polynomial up to Laurent units, and is associated to its reciprocal. Unique factorization in \(\mathbb Z[t,t^{-1}]\) therefore gives \(\det(u_n,V)=\eta G\) for a signed monomial \(\eta\). The baseline \(h=1\) satisfies the same pairing equation and gives some phase \(\eta_0\). Write \(u_n=(d,z)\). The coefficient rows for the difference
\(V-u_{n+1}\) are \((\bar d,s\bar z)\) and \((-z,d)\). Their determinant
is \(1-x_n^2\). Thus both coordinates are given by
\((-s\bar z,\bar d)(\eta-\eta_0)G/(1-x_n^2)\). Since
\(d=x_{n-1}\) is reciprocal, the second coordinate is
\[
 (V-u_{n+1})_2=\frac{x_{n-1}(\eta-\eta_0)G}{1-x_n^2}.
\]

For \(n\ge3\), the polynomial \(1+x_n\) in \(s\) has degree \(n-1\) and its roots sum to 2. In fact its numerator is \(2+2s+T_n\), where \(T_n\) has degree \(n\) and no \(s^{n-1}\) term, and division by \(s+2\) gives the next coefficient \(-2\) times the leading coefficient. Any root corresponding to \(|t|=1\) has \(s\le0\), since \(1+x_n>0\) on \(0<s\le2\). Hence some algebraic root lifts to a non-root-of-unity \(t\), giving a nonconstant irreducible noncyclotomic factor \(f\) of \(1+x_n\).
In the first case \(n=3\), this polynomial is \(1+2s-s^2\), with root
\(1+\sqrt2>2\). Here \(d=s-1\), and \((1+x_3)+d^2=2\) gives
coprimality over \(\mathbb Q[t,t^{-1}]\) directly. For general \(n\),
substituting \(T_n=-2s-2\) and \(T_{n-1}=-s\) into the adjacent
Chebyshev identity at a common root of \(1+x_n\) and \(x_{n-1}\)
gives \(2s(s+2)^2=0\). The values \(s=0,-2\) lift only to roots
of unity, so the selected noncyclotomic factor cannot divide
\(x_{n-1}\). The denominator of the Cramer formula is divisible by \(f\), so integrality forces \(f\mid\eta-\eta_0\). A nonzero difference of signed monomials has only cyclotomic nonconstant factors. We conclude \(\eta=\eta_0\) and then \(V=u_{n+1}\), since the Gram norm \(1-x_n^2\) is nonzero. In particular \(h\) fixes the slope of \(u_{n+1}\).

### The radial plane slopes have trivial H stabilizer

Use slope \(r=n/d\) in the plane coordinates \((d,n)\), and the \(u\)-adic valuation. The powers of \(A\) act by \(r\mapsto (-u)^k r\). The fixed slopes of \(C\) are
\[
 r_C=-1+\frac{u^2}{1-u+u^2},\qquad
 r'_C=-1-\frac{u^3}{1-u+u^2-u^3}.
\]
The ratio \((r-r_C)/(r-r'_C)\) is multiplied by \((-u)^{-k}\) under \(C^k\). The two domains of each generator are defined by strictly positive and strictly negative valuation of these quantities. The domains of \(C\) lie in valuation-zero slopes, hence are disjoint from the two \(A\) domains. The elementary ping-pong argument sends a point outside all four domains into the domain of the final applied syllable for every nonempty reduced \(H\) word. Any point conjugate to such a point has trivial stabilizer.

For \(m\ge3\), let \(r_m\) be the slope of \(u_m\). Put \(z=(-u)^{m-2}\). The first row of the radial recurrence gives \(r_m=(x_{m+1}/x_{m-1}-p)/(s\bar q)\). Substituting the radial formula and canceling \(1-u^2 z\) gives
\[
 A r_m=-\frac{1+u z}{1-z}.
\]
On the plane \(A C^{-1}=(A E)^2\). The two eigenlines of \(A E\) have slopes \(-1\) and \(1/s\) and eigenvalues \(-u\) and \(-u^{-2}\) respectively. Thus \(A C^{-1}\) multiplies the ratio \(Z=(r+1)/(r-1/s)\) by \(u^{-6}\). For \(A r_m\) the exact ratio is
\[
 Z_m=\frac{(1+u)(1+u^2)(-u)^{m-2}}{1+u+u^2+u^3(-u)^{m-2}}.
\]
Let \(j\in\{0,1,2,3,4,5\}\) be \(m-2\) modulo six. After applying \((A C^{-1})^{(m-2-j)/6}\), write the new ratio as \(N_j/(D_0+(-1)^m u^{m+1})\), where \(N_j=(-u)^j(1+u)(1+u^2)\) and \(D_0=1+u+u^2\). Recover a slope vector \((d,n)\) as
\[
 (s(D_0-N_j),-sD_0-N_j)+(-1)^m u^{m+1}(s,-s).
\]

The following six valuation certificates move this vector outside the four domains. On a plane vector, evaluate the four forms \(d,n,pn-qd,s\bar q n+pd\). A point is outside the four domains when the first two forms have equal finite valuation and the last two do too. For each \(j\), the table gives an additional action, the four form valuations on the first summand after that action, and the maximum difference of these valuations with the corresponding valuations on the acted-on perturbation vector \((s,-s)\), omitting zero perturbation forms. These are exact Laurent computations reproduced by `check_one_pivot.py`. For the actual \(m\), the shift \(m+1\) exceeds that maximum, so none of the four valuations can change.

| j | Additional action | Four base valuations | Maximum difference | Smallest m |
| ---: | --- | --- | ---: | ---: |
| 0 | \(a^3\) | \((2,2,2,2)\) | 4 | 8 |
| 1 | identity | \((-1,-1,-1,-1)\) | 0 | 3 |
| 2 | identity | \((-1,-1,0,0)\) | 0 | 4 |
| 3 | \(c^{-1}\) | \((-1,-1,0,0)\) | 0 | 5 |
| 4 | \(c^{-1}\) | \((0,0,0,0)\) | 0 | 6 |
| 5 | \(a^{-2}c^{-1}\) | \((1,1,0,0)\) | 2 | 7 |

This proves the slope stabilizer is trivial for every \(m\ge3\). In the case \(n\ge3\), take \(m=n+1\) to conclude \(h=1\).

### Short cases

For \(n=2\), use \(B^2e_1=(p,0,q)\) and \(B^3e_1=(D,p,-pq)\) with \(D=sN(q)=1-p^2\). A zero forces
\[
 H_2(h)(1,-q)=(\eta,-q\chi(h))
\]
with \(N(\eta)=1\) by the plane norm identity. The constant Laurent coefficient of this norm is a sum of squares, so \(\eta\) is a signed monomial. The entire target set of slopes is therefore \(\{\pm t^k(t-1):k\in\mathbb Z\}\). It is preserved by \(A\) and avoids both \(C\) domains. Slopes in the set with nonzero valuation lie in an \(A\) domain, and the two with valuation zero are \(\pm(1-u)\), whose differences to the two \(C\) fixed slopes have equal valuations. If \(h\) contains a \(c\) syllable, remove the exterior \(a\) powers and apply ping-pong to send the target set into a \(C\) domain, a contradiction. For \(h=a^k\) the second coordinate is \(-q\) and the required coordinate is \(-q(-u)^k\), so \(k=0\).

For \(n=1\), the equation pairs \(B e_1=(0,1,0)\) with \(H B^2 e_1\). The zero condition says that \(h\) fixes the infinite plane slope. Its stabilizer in \(H\) is \(\langle a\rangle\), by the same ping-pong argument. For \(n=0\), the zero follows from the orthogonal edge and the left \(H\) action.

Run the replay from the repository root to check the Laurent matrix identities, Cramer numerators, and six tabulated valuation certificates.

```sh
python3 -B notes/fold-one-pivot-pairing/check_one_pivot.py
```

The theorem treats arbitrary vertex words and unbounded lengths of the two stable runs. A path with multiple nonidentity vertex pivots requires an additional argument controlling the admissible turn recurrence.

## Integral scalar transfer along a path

Use the [integral folded lattice](fold-hnn-orbit.md) and its basis \((e_1,t e_3,n_A)\), with \(n_A=(1,1+t,t)^{\mathsf T}\). Dividing the Squier form by \(-1-t\) gives a Hermitian form \(h\) with Gram matrix \(\operatorname{diag}(1,1,s)\), where \(s=t+t^{-1}\). The normalized first pairing is \(x(w)=P_1(w)/(-1-t)\), the first coordinate of \(W(w)e_1\) in this lattice. The folding generators preserve the lattice. Consider any Bass–Serre path with vertex image vectors \(v_i\) of norm one. Consecutive vectors are orthogonal. The initial edge has an integral orthogonal frame \((v_0,v_1,n_1)\) of norms \((1,1,s)\), using the canonical edge frame or the reversed \(B^{-1}\) translate. At each turn define integral \(d_i,q_i\) by
\[
 v_{i+1}=d_i v_{i-1}+q_i n_i,\qquad N(d_i)+sN(q_i)=1.
\]
The update
\[
 n_{i+1}=-s\bar q_i v_{i-1}+\bar d_i n_i
\]
gives the next orthogonal integral frame. In the old frame its transition matrix has determinant \(-N(d_i)-sN(q_i)=-1\). For a nonbacktracking path, local injectivity of the HNN link gives \(q_i\ne0\). Put \(x_i=h(v_0,v_i)\) and \(z_i=h(v_0,n_i)/s\). This quotient is integral because the initial normal is radical modulo \(s\) and each update preserves that property. Then
\[
 x_{i+1}=d_i x_{i-1}+s q_i z_i,\qquad
 z_{i+1}=-\bar q_i x_{i-1}+\bar d_i z_i,
 \qquad (x_0,x_1,z_1)=(1,0,0).
\]
This isolates the exact noncancellation problem for faithfulness as a scalar recurrence with admissible turns. The even \(x_i\) are units modulo \(s\), and \(x_3=-s q_2\bar q_1\ne0\). Thus paths of even length and length three cannot give an orthogonal chord. In length five the first possible chord equation is
\[
 d_4 q_2\bar q_1+q_4\bar q_3 d_1+q_4\bar d_3\bar d_2\bar q_1=0.
\]
In \(R=\mathbb Z[t,t^{-1}]\), the norm identities give \((d_i,q_i)=(d_i,\bar q_i)=R\) because the norm equation expresses one as a linear combination in each ideal. The chord equation then implies \(q_4\mid q_2\bar q_1\) and \(\bar q_1\mid q_4\bar q_3\). All \(q_i(1)=0\) and \(d_i(1)=\pm1\) by positivity of \(N(d_i)+2N(q_i)=1\) at that specialization.

## Restrictions from the actual vertex group

The lattice plane at a vertex has two edge types with frame change
\[
 E=\begin{pmatrix}p&s\bar q\\q&-p\end{pmatrix},\quad p=s-1,\quad q=1-t,
\]
where \(E^2=1\). The two generators of \(H\) act on that plane by \(\operatorname{diag}(-t,1)\) and \(E\operatorname{diag}(-t^{-1},1)E\). The coefficients of a turn are the first column of the corresponding one of \(H(h),E H(h),H(h)E,E H(h)E\), up to Laurent unit phases relating frame choices. This supplies the exact admissibility constraint on the recurrence. Arbitrary local norm-one turn coefficients are more general than these matrices.

For a single-power vertex label, a stable-sign continuation has \(q_i\) associated to \(1-t\) and \(d_i\) associated to \(s-1\). A stable-sign reversal is Britton-reduced only when the nonzero power is on the complementary cyclic generator. In the same-type frame its coefficients before phase changes are
\[
 d_i=1+p^2(\lambda^m-1),\qquad q_i=pq(\lambda^m-1),\qquad \lambda=-t^{\pm1}.
\]
Thus the reversal has \(\nu_{\Phi_6}(d_i)=0\) and \(\nu_{\Phi_6}(q_i)\) one or two depending on whether \(3\nmid m\) or \(3\mid m\). The chord equation rejects a residue class whenever its three terms have a unique minimum valuation. This leaves tied cases, even for the single-power vertex words, so this valuation alone does not prove full noncancellation.

At \(t=1\) the two generators act on the first-order normalized slope \((q_i/d_i)/(t-1)\) by \(k\mapsto-k\) and \(k\mapsto-k-2\), while \(E\) acts by \(k\mapsto-k-1\). Hence \(q_i'(1)\) is odd for a stable-sign continuation and even for a reversal, regardless of the internal \(H\) word. The quadratic chord relation modulo two is automatic for all stable length-five sign patterns with signed sum \(\pm1\). This explains why the first-order parity of the turn labels leaves the first possible chord unresolved.

## Exact single-power pilot

The exact solver models every active vertex power as \(m=2k+r\), \(r\in\{0,1\}\). In the integral lattice \(A\) is diagonal with eigenvalues \(-t^{-1},-t,1\), and \(C=B^{-1}AB\). The scalar at the end of the path is a sum of Laurent terms with affine degrees in the \(k\)'s. At \(t=-1\) it equals \(1-\mathrm{bexp}(w)^2\). Thus a candidate has signed stable sum \(\pm1\). Inversion carries either pairing zero to the other and permits taking signed sum \(+1\). The endpoint \(H\) factors scale the pairing by Laurent units.

Each zero obeys the exact value and derivative equations at \(t=\pm1\). Then one selects a nonzero support term and branches on a same-degree term of different slope. Slopes are even in each integer parameter, so differing degree parity is impossible. Integer elimination gives all solutions to each affine equality and reduces dimension. Lattices that force a reversing exponent to zero are outside the Britton-reduced sector. Empty support with admissible parameters would give a nontrivial commutator by the double-coset theorem. The `check_transfer.py` replay independently compared 111 exact paths using the scalar recurrence, its four-turn expansion, the affine-mode polynomial, and direct Laurent Burau pairing.

```sh
python3 -B notes/fold-one-pivot-pairing/check_double_cosets.py
python3 -B notes/fold-one-pivot-pairing/check_transfer.py
python3 -B notes/fold-one-pivot-pairing/five_edge_powers.py --max-reversals 2
python3 -B notes/fold-one-pivot-pairing/five_edge_powers.py --cyclotomic-jets --max-reversals 4 --pattern=+-+-+
```

The first bounded-shape pilot with one or two reversals and identity continuation tiles covered all 16 parity cases. It excludes the five balanced sign patterns in this sector for all permitted nonzero reversal powers. A second exact pilot treats the alternating balanced sign pattern with
four nonzero complementary single powers. Inversion covers the
opposite balance. It checks 1,296 exponent classes modulo six, with
1,150 rejected by an exact cyclotomic value test and the remainder
closed by Laurent support. These computations concern the specified
power templates. The full target is to rule out vanishing of the scalar transfer for every nonbacktracking path with admissible \(H\)-turns. A length-five exclusion for arbitrary \(H\) labels would remove the first possible orthogonal chord. Longer odd lengths still need the same uniform noncancellation argument.
