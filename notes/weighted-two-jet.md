# A two-jet invariant for mixed square turns

[Task](../tasks/weighted-two-jet.md)

Use the Laurent matrices $H,T$ and the square turns
$Q=H^2T$, $M=H^2T^{-1}$ from the reviewed ping-pong task.
All matrices multiply columns in written order, acting from right to left.

## Weighted state and exact recurrences

Take a normalized weighted vector with Laurent coordinates
$$x=a+bt+O(t^2),\qquad y=ct^2+O(t^3),\qquad
z=ct^2+kt^3+O(t^4).$$
The corresponding polynomial coordinates are $(x,z/t^2,(y-z)/t^3)$.
The coefficient computations below hold for arbitrary polynomial remainders.
Write $W=t^3M^3$, $R=t^3H^2M^2$, $P=t^2Q$, $V=t^3QM$, and $S=t^3QM^2$.
All five normalize to polynomial matrices in the weighted basis.
The first two rows of their constant and linear coefficients, certified by
the companion exact arithmetic check, give
$$
\begin{aligned}
W(a,c,b,k)&=(a,c+a,b-2a,k-c+b-3a),\\
R(a,c,b,k)&=(c,-a,k-c,a-b-c),\\
P(a,c,b,k)&=(-a,-a,a-b,a-b),\\
V(a,c,b,k)&=(a,a,b-a+c,b-a+c),\\
S(a,c,b,k)&=(-a-c,-a-c,2a+c-b-k,3a+c-b-k).
\end{aligned}
$$

The first two polynomial coordinates of $P$ agree modulo $t^3$ on every
weighted input. This follows directly because their difference in original
coordinates is $(1-t^2)z-y$. The constant coefficient of the third weighted
coordinate of $P$ is also $-a$. Its analogue for $S$ is $-a-c$.

## A decreasing integral quantity

Define $I(a,c,b,k)=2(ak-cb)-c^2$. Substitution yields
$$I(Wv)=I(v)-3a^2,\qquad I(Rv)=I(v)-a^2-c^2.$$
The first pair $(a,c)$ is transformed by integral matrices of determinant
one. In particular $\gcd(a,c)$ is preserved.

Start an intervening $W,R$ run with the canonical jets $(a_0,a_0,b_0,b_0)$,
where $a_0\ne0$. Initially $I=-a_0^2$. If $a$ vanishes at the end of the run,
there was an $R$ step, so $I<-a_0^2$. Also $c=\pm a_0$ by gcd
preservation. Therefore $I=-2cb-c^2<-c^2$ and $cb>0$.
The normalized $P$ has zero constant output on all three weighted
coordinates in this case, but its first two linear coefficients are
both $-b\ne0$. Divide by $t$ once to obtain a canonical state again.
Equality of the next coefficients follows because the first two
coordinates agreed modulo $t^3$ before dividing. When $a\ne0$, $P$
already returns a canonical state without any valuation loss.

The normalized $V$ also resets canonically. If $a=0$, its three
constant coefficients vanish and its first two linear coefficients
are $b+c$. The strict energy inequality gives $cb>0$, so $b+c\ne0$.
After dividing by $t$, the two first derivatives agree again because
the difference between the first two rows of $V$ in degree two only
involves the first input column, whose constant is zero.

This proves that **every nonempty product of the unscaled macros
$M^3$, $H^2M^2$, $Q$, and $QM$ has nonidentity matrix over the integral
Laurent ring**. Start on the canonical vector $(1,t^2,t^2)$.
The $W,R$ transforms preserve the nonzero weighted leading pair and
each contributes a drop of three. Each $P$ or $V$ contributes its nominal drop (two or three),
possibly reduced by one from the extra division. An identity
matrix would leave the original weighted vector unchanged and could not
have any strictly positive net drop. The result applies in particular
to cyclic square-syllable words that can be partitioned into these
macros, including negative-turn exponent-four blocks
$H^4T^{-1}H^2T^{-1}=H^2M^2$ and arbitrarily many positive resets $Q$.

## The adjacent reset S

One $S$ collision after an arbitrary $W,R$ run is also controlled.
If $c=-a$, the initial gcd forces $|a|=|a_0|$ and the run contains $R$
since $W$ fixes $a$ and increases $c/a$ starting from one. Thus
$I<-a^2$ and $a(b+k)<0$. Put $\beta=b+k-a$. The full weighted constant
of $S$ vanishes, and after dividing by $t$ the first pair is
$(-\beta,a-\beta)$. Both entries are nonzero since $\beta$ has sign
opposite to $a$. For the first short example $S R P$, a canonical input
after $P$ has $b=k$, and $\beta=-2a$ at the collision. It emerges with
first pair $(2a,3a)$.

A general nominal $S$ step resets the leading pair to $(a',a')$ with
$a'=-a-c$, but the two first derivatives differ by $a$. Hence its new
value is $I'=2a'a-(a')^2$. The canonical energy estimate can fail when
$a'a>0$. Subsequent arbitrary $S$ resets, all even widths, and the full
faithfulness challenge require further control of these residues.

For an exact obstruction to a uniform one-loss estimate with arbitrary
$S$ resets, start with $(1,t^2,t^2)$ and apply $W,W,W,R,W,R$ in that
action order. The first pair is $(3,-4)$. Next apply $S$, giving
$(1,1)$ with $k-b=3$ and $I=5$. The following $R,W,R$ steps decrease
$I$ by six and give $(a,c,b)=(0,-1,0)$. A final $P$ kills both full
weighted jets, with exact loss two and leading weighted vector
$(53,53,53)$. A large positive syllable can also introduce two-loss
resets without $S$. With $U=t^2H^2$, the same seed followed in action
order by $P,U,R,P$ has last-step loss two and recovered weighted
leading vector $(2,2,2)$. The consecutive $P,U$ combine to the
normalization of $H^4T$.

These obstructions concern the local valuation estimate. In both examples
the full word has strict net decrease in the weighted valuation.

The finite coefficient inputs were checked by
`python3 notes/weighted-two-jet.py` using exact integer Laurent arithmetic.
The recurrence and detection results above are paper proofs.
