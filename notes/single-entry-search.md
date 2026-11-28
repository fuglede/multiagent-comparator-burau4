# Single-entry search for an integral kernel braid

The search tested every conjugating folding word of reduced length at most 21. It found no word with zero integral Laurent entry and a nonidentity candidate commutator. The full radius-17 run and radius-21 run with a suffix reduction checked every modular survivor that could give a kernel witness.

## Exact criterion

Use the folding basis $a=\sigma_3\sigma_1^{-1}$ and $b=\sigma_2a\sigma_2^{-1}$. Put $s=\sigma_1$, $u=\sigma_2$, $D=(us)^3$, and $P(w)=(\rho(\mathrm{foldFree}(w)))_{31}$ with one-based indices. The candidate is
$$
\kappa(w)=[D,\mathrm{foldFree}(w)\,s\,\mathrm{foldFree}(w)^{-1}],
\qquad [x,y]=xyx^{-1}y^{-1}.
$$
The challenge matrices give $\rho(us)e_2=e_1$, so this is the companion single-entry pairing for $g=(us)^{-1}\mathrm{foldFree}(w)^{-1}$, with $P(w)=(\rho(g^{-1}))_{32}$. The Artin matrices in the companion's `Burau4/NoodlePairing.lean` agree entrywise, and its two folding generators are the inverses of ours.

For the direct check in this basis, write $W=\rho(\mathrm{foldFree}(w))$, $v=(1,1+t,1+t+t^2)^{\mathsf T}$, and use the form
$$
J=\begin{pmatrix}
-(1+t)&1&0\\
t&-(1+t)&1\\
0&t&-(1+t)
\end{pmatrix}.
$$
Let $*$ denote transpose followed by entrywise $t\mapsto t^{-1}$. The Artin matrices satisfy $W^*JW=J$ by checking the generators and taking products and inverses. Also
$$
\rho(D)=t^3 I+(1-t)v e_3^{\mathsf T},\qquad
\rho(s)=I+e_1 e_1^{\mathsf T}J,\qquad
Jv=-(1+t)(1+t^2)e_3.
$$
The rank-one part of $W\rho(s)W^{-1}$ is $xy$, where $x=We_1$ and $y=e_1^{\mathsf T}JW^{-1}$. The two scalar pairings needed for this rank-one part to commute with $ve_3^{\mathsf T}$ are $e_3^{\mathsf T}x=P(w)$ and $yv=-(1+t)(1+t^2)\overline{P(w)}$, using $JW^{-1}=W^*J$. Thus $P(w)=0$ implies $\rho(\kappa(w))=I$.

The Artin conjugation identities in `Proofs/FoldKernel.lean` give the substitutions
$$
\tau(a)=a,\quad \tau(b)=a^{-1}b,\qquad
\mu(a)=b,\quad \mu(b)=ba^{-1}b.
$$
They represent conjugation by $s$ and $u$. In particular $\mu\tau$ sends $a\mapsto b$ and $b\mapsto a^{-1}b$. Set $\theta=(\mu\tau)^3$ and $z=w\tau(w)^{-1}$. The braid inside the commutator is $\mathrm{foldFree}(z)s$ and $D$ commutes with $s$, so
$$
\kappa(w)=\mathrm{foldFree}(\theta(z)z^{-1}).
$$
The search uses free reduction of this explicit candidate. The Lean theorem `Burau4.SingleEntry.unfaithful_of_entry` combines $P(w)=0$ with a nontrivial free candidate word, using injectivity of `foldFree`.

## Trivial candidates and faithfulness

Put $L=b^{-1}aba^{-1}$. Substituting into the two free generators shows that $\theta^2$ is conjugation by $L$. If $\theta(z)=z$, then $z$ commutes with $L$. The word $L$ is cyclically reduced and has no proper power root, since its four letters are distinct. The cyclic centralizer theorem for a free group gives $z=L^k$. The $a$ exponent sum of $z=w\tau(w)^{-1}$ is the $b$ exponent sum of $w$. It is zero when $z=L^k$, so $w$ has zero $b$ exponent sum.

To recover $k$, use the integer Heisenberg group with multiplication
$$
(x,y,q)(x',y',q')=(x+x',y+y',q+q'+xy').
$$
Send $a$ to $(1,0,0)$ and $b$ to $(0,1,0)$. The image of $L$ is $(0,0,1)$. The shear is intertwined by the homomorphism
$$
(x,y,q)\longmapsto (x-y,y,q-y(y+1)/2),
$$
as follows by checking its multiplication law and its values on $a,b$. It fixes every triple with $y=0$. Hence $z$ has trivial image and $k=0$. Conversely $z=1$ gives the trivial candidate. By injectivity of `foldFree`, the braid $\kappa(w)$ is therefore trivial exactly when $\tau(w)=w$.

Write a reduced word as $a$ runs separated by single letters $b^{\pm1}$. The shear inserts $a^{-1}$ before each $b$ and $a$ after each $b^{-1}$. These insertions cancel across any interior $a$ run when the surrounding $b$ signs are opposite. With equal surrounding signs the run changes by one. Even if it becomes empty, the same-signed $b$ letters do not cancel. A leading or trailing insertion changes the corresponding end $a$ run. Thus a word is fixed exactly when it has no $b$ letters, or the $b$ signs alternate beginning with $b^{-1}$ and ending with $b$. Equivalently, the fixed group is $\langle a,b^{-1}ab\rangle$. Each fixed word commutes with $s$ after applying `foldFree`, so its matrix preserves the $(-t)$-eigenline $\langle e_1\rangle$ of $\rho(s)$. Thus $P(w)=0$ on this subgroup.

Consequently, the implication $P(w)=0\Rightarrow \tau(w)=w$ for every folding word is equivalent to faithfulness. Under faithfulness the pairing implies a kernel braid and hence a trivial candidate. Conversely, if the implication holds, a nonidentity integral folding-kernel word $w$ must be fixed by $\tau$. A nonidentity pure power of $b$ fails the fixed-word criterion, so $w$ has an $a$ letter. For a positive integer $N$ larger than the length of $w$, the reduced word $b^N w b^{-N}$ begins with a positive $b$, since the inner $a$ letter prevents the two exterior powers from meeting. This conjugate is still in the kernel and has $P=0$, yet it fails the fixed-word criterion. Thus the folding representation is injective, and the checked fold reduction implies faithfulness of $\rho$. The fixed-group characterization above is a paper argument.
Lean's `Burau4.SingleEntry.faithful_iff_single_entry` proves the exact
equivalence with triviality of the free candidate word whenever
$P(w)=0$. In its converse, a hypothetical kernel word has a shear
displacement in the kernel. If the candidate is trivial, the
displacement commutes with $L$. Mathlib's cyclic centralizer theorem
expresses these two words as powers of a common word. The torsion-free
Heisenberg quotient detects $L$ and therefore forces the displacement
to be trivial. Applying the same argument to the kernel word and its
$b^{-1}$-conjugate shows that the word commutes with $a$. The
Heisenberg quotient detects $a$, so the kernel word is trivial. The companion's `Burau4/Pairing.lean` proves `faithful_iff_linear_pairing` for a related outer half-twist pairing.

## Enumeration and results

At $t=2$ modulo $1{,}000{,}000{,}007$, enumerate the full radius-17 ball and propagate the row $e_3^{\mathsf T}\rho(\mathrm{foldFree}(w))$ when appending each letter. Immediate inverse extensions are skipped. The row is calculated from the specialized challenge Artin matrices, with independent checks on the folding formulas and inverse pairs.

For the second sieve, trailing powers of $a$ can be removed. The relation $a s=s a$ preserves the candidate when replacing $w$ by $wa^k$, and the fold matrix sends $e_1$ to $-t^{-1}e_1$. Hence $P(wa^k)=(-t^{-1})^k P(w)$ and vanishing is invariant over the Laurent ring and each specialization used here. The empty word and words ending in $b$ or $b^{-1}$ suffice. Prepend letters from these endings and propagate $\rho(\mathrm{foldFree}(w))e_1$ at $t=3$. Through radius $r$ the full enumeration visits $2\cdot 3^r-1$ words and the suffix enumeration visits $3^r$ representatives.

Both sieves use exact finite arithmetic. The depth-first traversal uses space linear in the radius apart from the output of modular survivors. For each survivor, the Python replay computes the free candidate word and checks the fixed-word characterization. It independently counts the expected trivial words by counting alternating $b$ signs and compositions of the nonzero interior $a$-run lengths. Every remaining survivor is checked using sparse integral Laurent coefficients. A surviving exact zero would also be checked by evaluating both Artin and folding expansions of its candidate. The present rejections split into rational specialization zeros and zeros only after reduction modulo the prime.

| Enumeration | Radius | Visited | Modular zeros | Trivial braids | Rational specialization rejections | Prime-only rejections | Exact witnesses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Full, $t=2$ | 17 | 258,280,325 | 199,717 | 196,785 | 2,932 | 0 | 0 |
| Suffix representatives, $t=3$ | 19 | 1,162,261,467 | 262,066 | 262,059 | 0 | 7 | 0 |
| Suffix representatives, $t=3$ | 21 | 10,460,353,203 | 1,049,237 | 1,049,203 | 0 | 34 | 0 |

The radius-21 sieve took about 31 seconds on the development machine. The table is an external bounded computation. The Lean criterion applies to exact candidates of any length.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic notes/single-entry-search.cpp -o /tmp/burau-entry-search
/tmp/burau-entry-search 17 > /tmp/burau-entry-survivors-17.txt 2> /tmp/burau-entry-counts-17.txt
python3 notes/single-entry-search.py /tmp/burau-entry-survivors-17.txt /tmp/burau-entry-counts-17.txt
/tmp/burau-entry-search 21 quotient > /tmp/burau-entry-survivors-21.txt 2> /tmp/burau-entry-counts-21.txt
python3 notes/single-entry-search.py --quotient /tmp/burau-entry-survivors-21.txt /tmp/burau-entry-counts-21.txt
```

## Lean verification

```sh
lake build Proofs.SingleEntry
lake env leanchecker Proofs.SingleEntry
lake env lean --stdin <<'LEAN'
import Proofs.SingleEntry

#print axioms Burau4.SingleEntry.unfaithful_of_entry
#print axioms Burau4.SingleEntry.faithful_iff_single_entry
LEAN
./scripts/check
```
