# Pairing transported outer half-twists

This sieve tests for an integral kernel commutator using a Laurent
pairing different from the disk-twist row. It checked all folding
words through reduced length 20 for the two indicated half-twists
and found no candidate with nontrivial free commutator.

Let \(S_j=\sigma_j\), \(W=\rho(\operatorname{foldFree}(w))\),
and let \(J\) be the scaled Squier form from the single-entry task.
For \(j=1,3\), put
\[
 P_j(w)=e_1^{\mathsf T}JWe_j,\qquad
 T_j(w)=[S_1,\operatorname{foldFree}(w)S_j\operatorname{foldFree}(w)^{-1}].
\]
The rank-one part of \(\rho(S_1)\) is \(e_1e_1^{\mathsf T}J\).
That of the transported \(S_j\) is
\(We_j e_j^{\mathsf T}J W^{-1}\). If \(P_j(w)=0\),
their product in the first order is zero. The scalar for the
other order is \(e_j^{\mathsf T}JW^{-1}e_1\).
It equals \(t\overline{P_j(w)}\) by \(W^*JW=J\) and
\(J^*=t^{-1}J\). Both products vanish, so
\(\rho(T_j(w))=I\).

The first shear \(\tau\) sends \(a\) to \(a\) and \(b\) to
\(a^{-1}b\). Put \(z=w\tau(w)^{-1}\) for \(j=1\) and
\(z=w a\tau(w)^{-1}\) for \(j=3\). Since \(S_3=\operatorname{foldFree}(a)S_1\),
the transported half-twist is \(\operatorname{foldFree}(z)S_1\).
Its commutator with \(S_1\) is
\(\operatorname{foldFree}(\tau(z)z^{-1})\). Hence a Laurent zero and
a nonempty reduced candidate word give an integral kernel braid.

## Converse

Suppose \(P_3(w)=0\) implies \(\tau(z)=z\) for every folding
word \(w\). Let \(N\) be the kernel of the Laurent representation
on the folding group, and write
\[
 D(v)=v a\tau(v)^{-1}a^{-1},\qquad C(u)=\tau(u)^{-1}u.
\]
The shear preserves \(N\) since it is conjugation by \(S_1\).
For \(v\in N\), the third pairing vanishes and \(D(v)\) belongs
to \(N\) and is fixed by \(\tau\). It satisfies
\(D(uv)=uD(v)u^{-1}D(u)\). Applying the shear to this identity
for \(u,v\in N\) shows that \(C(u)\) commutes with \(D(v)\).
Applying the same argument to \(a v a^{-1}\) shows that \(C(u)\)
commutes with \(a D(v)a^{-1}\), since the shear fixes \(a\).

If some \(C(u)\) is nontrivial, the cyclic centralizer of \(C(u)\)
shows that \(D(v)\) commutes with \(a D(v)a^{-1}\) for every
\(v\in N\). When \(D(v)\ne 1\), conjugation by \(a\) preserves
its centralizer. Indeed, the centralizers of two commuting
nonidentity free words coincide. This cyclic group has a
nontrivial generator \(c\), and conjugation must send \(c\) to
\(c\) or \(c^{-1}\). Thus \(a^2\) centralizes \(c\), and
commutative transitivity with the nonidentity word \(a^2\)
implies that \(a\) centralizes \(c\) and hence \(D(v)\).
The Heisenberg filter already excludes nonidentity elements of \(N\)
that commute with \(a\). We get \(D(v)=1\) for all \(v\in N\),
so \(\tau(v)=a^{-1}va\) there. For \(v=b^{-1}wb\) with \(w\in N\),
substitution gives \(\tau(v)=v\). Hence \(v\) commutes with \(a\)
and is trivial.

If every \(C(u)\) is the identity, the shear fixes all of \(N\).
Applying it to \(b^{-1}wb\) shows that \(a\) commutes with \(w\),
and again \(w=1\). The folded representation is therefore faithful,
which implies four-strand faithfulness by the folding reduction.
The forward implication follows from the kernel commutator construction.

## Replay

Replacing \(w\) by \(a^u w a^v\) scales the pairing by units.
The first covector is a left eigenvector of the folding matrix of \(a\)
with eigenvalue \((-t)^{-1}\). The first and third coordinate axes
are right eigenvectors with eigenvalues \((-t)^{-1}\) and \(-t\).
The replacement conjugates the candidate by \(\operatorname{foldFree}(a)^u\)
since \(a\) commutes with both outer half-twists. Thus it suffices
to test the empty word and words beginning and ending in b or B.
The DFS traverses freely reduced words starting in either b sign
and checks the indicated endings. Its initial row at each
specialization is \((-(1+t),1,0)\).
At \(t=3\) modulo 65,521 and \(t=5\) modulo 1,000,000,007
a nonzero pairing rules out a Laurent zero.

| Radius | Visited nodes | Checked words | First modulus, j=1 | First modulus, j=3 | Both moduli, j=1 | Both moduli, j=3 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 2,187 | 1,095 | 114 | 108 | 114 | 108 |
| 20 | 3,486,784,401 | 1,743,392,201 | 2,060,156 | 2,060,378 | 2,038,982 | 2,038,814 |

The independent exact Laurent calibration at radius seven
matches the 222 pairs from the modular checks. The C++ free
screen calculates \(\tau(z)z^{-1}\) by signed substitution
and free reduction on every emitted pair. All candidates
at both radii reduce to identity. The Laurent replay checks
any nontrivial candidate surviving the free filter and then
checks both Artin and folding expansions if it finds a zero.
The radius-20 DFS took about 45 seconds. Run the following from the
repository root.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic notes/fold-outer-pairing.cpp -o sweep
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic notes/fold-outer-pairing-screen.cpp -o screen
./sweep 7 > pairs7 2> counts7
python3 notes/fold-outer-pairing.py pairs7 --calibrate 7
./sweep 20 > pairs20 2> counts20
./screen < pairs20 > pairs20-nontrivial 2> screen20
python3 notes/fold-outer-pairing.py pairs20-nontrivial
test ! -s pairs20-nontrivial
```

## Paper reduction to two orthogonal double cosets

Put \(F=F(a,b)\), \(c=b^{-1}ab\), \(H=\langle a,c\rangle\),
and \(K=bHb^{-1}\). Use the challenge folding representation \(W\),
the Squier form \(J\), and the pairing \(P_j(w)=e_1^\mathsf T J W(w)e_j\).
Then faithfulness is equivalent to the following double-coset identity:
\[
 \{w:P_3(w)=0\}=HK\;\cup\;H b^{-2}K.
\]
The proof uses the checked third-pairing equivalence and Britton's
normal form. This HNN calculation is a paper argument.

The shear fixes \(a,c\) and sends \(b\) to \(a^{-1}b\). Its mapping
torus \(G=F\rtimes_\tau \langle s\rangle\) is an HNN extension of
\(G_0=H\times\langle s\rangle\), with stable letter \(b\). Here \(H\)
is free on \(a,c\), and the associated subgroup isomorphism is
\[
 b^{-1}(a^k s^\ell)b=c^{k-\ell}s^\ell.
\]
Indeed the presentation uses \(b^{-1}ab=c\) and \(b^{-1}asb=s\),
together with \([s,a]=[s,c]=1\). Eliminating \(c\) gives the mapping
torus presentation. In particular \(b s b^{-1}=a s\) and
\(b^{-1}s b=c^{-1}s\).

For \(x\in F\), take a Britton-reduced normal form
\(h_0 b^{\varepsilon_1} h_1\cdots b^{\varepsilon_n}h_n\) in
\(F=\langle H,b\mid b^{-1}ab=c\rangle\). It is also reduced in
\(G\), since intersecting either associated subgroup with \(F\)
gives \(\langle a\rangle\) or \(\langle c\rangle\), respectively.
The innermost conjugation in \(x s x^{-1}\) sends \(s\) to \(a s\)
or \(c^{-1}s\) according to \(\varepsilon_n\). If \(n\ge 2\), the
next pinch would require that an \(H\)-conjugate of the resulting
\(a\) or \(c^{-1}\) belong to an associated cyclic subgroup in \(H\).
The wrong cyclic subgroup is excluded by the two abelianization
coordinates of \(H\). For the correct cyclic subgroup, the
conjugating element \(h_{n-1}\) lies in that subgroup by the cyclic
centralizer of the corresponding free generator. In this case
\(\varepsilon_{n-1}=-\varepsilon_n\) and the original expression
for \(x\) has a Britton pinch. Thus no next pinch is possible,
and \(x s x^{-1}\) is outside \(G_0\). For \(n=1\) it lies inside
\(G_0\) and its \(H\) coordinate is a conjugate of \(a\) or
\(c^{-1}\), hence nonidentity. For \(n=0\) it equals \(s\).
This proves \(\operatorname{Fix}(\tau)=H\) as well as
\[
 [s,x s x^{-1}]=1\quad\Longleftrightarrow\quad
 x\in H\cup H b H\cup H b^{-1}H.
\]
Indeed if \(x s x^{-1}=d s\), commutation is precisely
\(\tau(d)=d\), or \(d\in H\).

The same free commutator is tested by the first-pairing candidate
word, and its vanishing matches actual braid commutation by the
injective free folding map. For \(x\in H\), the matrix \(W(x)\)
commutes with the first rank-one reflection, so acts by nonzero
scalars on its axis and left covector over \(\mathbb Q(t)\).
It follows that \(P_1(x)\ne 0\), since \(P_1(1)=-1-t\).
On the other two double cosets the pairing vanishes. For \(b\)
this follows from \(W(b)e_1=t e_3\). For \(b^{-1}\) it follows
from the form isometry and \(J^*=t^{-1}J\), since
\(P_1(b^{-1})=t\overline{P_1(b)}\). Left and right multiplication
by \(H\) scale \(P_1\) by nonzero factors. Therefore
\[
 P_1(x)=0\ \text{ and the first candidate is trivial}
 \quad\Longleftrightarrow\quad x\in HbH\cup Hb^{-1}H.
\]
The equation \(W(b)e_1=t e_3\) gives \(P_1(wb)=t P_3(w)\).
The braid equation \(\sigma_3=\operatorname{foldFree}(b)\,\sigma_1\,
\operatorname{foldFree}(b)^{-1}\) identifies the two candidate
commutators. Replacing \(x\) by \(wb\) in the last equivalence
gives the right-hand side \(HK\cup H b^{-2}K\).
The checked third-pairing theorem supplies the faithfulness
criterion.

Equivalently, consider the map from the vertices \(xH\) of the
Bass–Serre tree to the Squier lines \(W(x)\langle e_1\rangle\).
Faithfulness holds if and only if any two vertices whose image
lines are orthogonal were adjacent in the tree. The criterion
concerns all orthogonal pairs. Every edge maps to such a pair.

Run `python3 notes/fold-outer-pairing-hnn.py` to compare the exact
free-word candidate classifications through length ten and the Laurent
pairings through length seven. The free replay checks 236,194 word-axis
pairs. The Britton normal-form and graph characterizations above are
paper deductions.
