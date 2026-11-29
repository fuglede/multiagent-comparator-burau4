# Arc tracks with a width-two end band

Every connected normalized track at a positive geometric intersection level with exactly one of \(w_8,w_9,w_{12}\) zero and a width-two end band has nonzero integral Laurent pairing. The only such tracks with \(P(-1)=0\) have weights \((a,b,c,d,h)=(3n,n,n+1,n+1,2n)\), where \(n\) is the positive even intersection count. Their Laurent polynomials have \(n\) terms on two disjoint supports. The proof uses the switch and endpoint conventions of the exact arc replay. [Fullarton–Shadrach v2, §§3–4](https://arxiv.org/pdf/1610.04648v2#page=8)

## Return maps and parity

Write \((a,b,c,d,h)=(w_0,w_1,w_2,w_3,w_{14}/2)\), with \(a,b,h\) even and \(c,d\) odd. Let \(k_L=a+b-h=w_8\), \(k_R=c+d-h=w_{12}\), and \(r_L=\min(k_L,2b-k_L)=\min(w_8,w_9)\). The endpoint inequalities I1 and T1 give \(k_R<c,d\). If \(a<h\), I2 implies \(b<c<h\). If \(a\ge h\), T4 implies \(b<d<h\). In either case \(b<h\), giving \(k_L<a\). The switch inequalities give \(0\le k_L\le2b\) and \(0\le k_R\).

Here are the left and right return maps \(L,R\) on the original \(2h\) rail-14 lane indices. One return starts facing the indicated side and ends facing the opposite side. Both fix the symmetric end bands and rotate the middle interval.

| Side | Band width at each end | Shift in the middle |
| --- | ---: | ---: |
| Left, \(k_L\le b\) | \(k_L\) | \(2(a-k_L)\) |
| Left, \(k_L\ge b\) | \(2b-k_L\) | \(2(k_L-b)\) |
| Right | \(k_R\) | \(2(c-k_R)\) |

These formulas follow by ordering the small-rail bundles at the switches in Figure 5. On the left, put \(k=k_L\) and \(u=2b-k=w_9\). Inputs \(\ell<u\) go first along rail 9 and reach the \(p_2\) cap at index \(\ell\). They take connector 8 if \(\ell<k\), and otherwise return by rail 9. Inputs \(\ell\ge u\) go first along rail 10 and reach the \(p_1\) cap at index \(\ell-u+k\). They return by rail 10 if this is less than \(w_{10}=2a-k\), or equivalently if \(\ell<2h-k\). The remainder take connector 8 at index \(z=\ell-(2h-k)\) and reach the \(p_2\) cap at index \(z+u\). These return by rail 9 if \(z+u\ge k\) and take connector 8 back to \(p_1\) otherwise. For \(k_L\le b\), the first and last \(k_L\) inputs visit both caps and return at the original index. The middle inputs make one cap turn. Their shifts are \(2(a-k_L)\) and \(-2(b-k_L)\), whose difference is the middle interval length \(2(h-k_L)\). For \(k_L\ge b\), all \(2b-k_L\) first-branch inputs visit both caps and return unchanged, as do the last \(2b-k_L\) inputs. In between, a one-turn branch adds \(2(k_L-b)\), and a three-turn branch subtracts \(2h-2b\). The difference is \(2(h-(2b-k_L))\), the middle interval length in this case. The three-turn branch goes counterclockwise around \(p_1\), around \(p_2\), then clockwise around \(p_1\). On the right, \(k_R<c,d\) puts the two-cap returns in both \(k_R\)-wide end bands. The middle shifts are \(2(c-k_R)\) and \(-2(d-k_R)\), whose difference is \(2(h-k_R)\). The two left formulas agree modulo the middle interval length at \(k_L=b\).

Every shift and band width is even. A connected boundary curve gives two oriented cycles on rail 14, one on odd lanes and one on even lanes. Reversing traversal sends a leftward lane index \(\ell\) to the rightward index \(2h-1-\ell\), so it exchanges the parities. On scaled odd lanes \(x=(\ell-1)/2\) put \(J(x)=h-1-x\). The two returns satisfy \(JLJ=L^{-1}\) and \(JRJ=R^{-1}\). Accordingly the involution \(V=RJ\) reverses the complete return \(T=RL\), since \(VTV=T^{-1}\).

The test arc starts at the leftward input \(C=(c-1)/2\). Its terminal rightward input is \(D=(d-1)/2\). We have \(R(J(C))=C\) and \(R(D)=J(D)\). For a full right rotation this follows from the shift \(c\) and \(c+d=h\). For a width-two right band the two cap indices and their reflections are in the middle interval because \(c,d>2\). The shift is \(c-2\) and \(c+d=h+2\). Thus \(C\) and \(J(D)\) are distinct fixed points of \(V\). On the connected cycle they are the two fixed positions of a reflection, exactly \(N=h/2\) steps apart. The arc traverses these \(N\) returns and stops at the last rightward input, before the final cap turn.

Write \(u_i=T^i C\), \(q_i=L(u_i)\), with indices modulo \(h\). Reversal gives \(V(u_i)=u_{-i}\) and
\[
u_{-i-1}=Jq_i, \qquad q_{-i-2}=J(Rq_i).
\]
A fixed left input at step \(i\) therefore has its reflected partner at step \(-i-1\), and a fixed right input has its partner at \(-i-2\). A width-two band fixes exactly the two endpoints \(0,h-1\) on scaled lanes. The left reflection pairs the two half-cycles. The right reflection does the same except at indices \(N-1\) and \(h-1\), whose right inputs \(D\) and \(J(C)\) are interior. In either case exactly one fixed input of the partial rotation occurs on the test arc.

Every non-band left return leaves one crossing term after empty bigon removal, and changes the deck level by an odd number. At incoming level \(j\), that term evaluates to \(-(-1)^j\) at \(-1\). A clockwise or counterclockwise turn at \(p_1\) gives \(-t^j\) or \(+t^{j-1}\), respectively. At \(p_2\) the terms are \(+t^{j+1}\) or \(-t^j\). On the three-turn branch the middle turn cancels one of the \(p_1\) terms, leaving \(+t^{j-1}\) or \(-t^{j-2}\). A left end-band return changes the level by an even number and gives two terms that cancel in the same exponent. A right return gives no terms and changes the level by an odd number except in its end bands, where its change is even. These rules use the crossing and deck-step order in Figure 3. [Fullarton–Shadrach v2, Figures 3, 5, and 9](https://arxiv.org/pdf/1610.04648v2#page=7)

Hence a width-two end band gives one sign reversal in the list of actual crossing terms at \(-1\). If \(P(-1)=0\), the reversal must follow exactly \(n/2\) terms. In the left-band case \(n=N-1\), and the fixed left input is at step \(i=(N-1)/2\), indexed from zero. Its reflected partner is \(-i-1\), differing by \(-N\). In the right-band case \(n=N\) and the fixed right input is at \(i=N/2-1\), with partner \(-i-2\), again differing by \(-N\). Thus in the cycle of inputs to the partial rotation, \(0\) and \(h-1\) are opposite. This uses the cycle \(RL\) when the left side is partial and \(LR\) when the right side is partial.

## Opposite endpoints determine both shifts

Let \(h=2N\ge4\). On \(\{0,\ldots,h-1\}\), rotate the interval \(\{1,\ldots,h-2\}\) by \(r\) modulo \(h-2\), fixing the two endpoints. Follow this partial rotation by the full rotation adding \(s\) modulo \(h\). Normalize \(0\le r<h-2\) and \(0\le s<h\), and suppose \(r+s\) is odd. Assume the resulting permutation is one cycle with the fixed points of the partial rotation opposite in the cycle.

Follow the \(N\)-step path from \(0\) to \(h-1\). It has one endpoint input and \(N-1\) distinct interior inputs. Let \(z\) count the interior inputs where adding \(r\) wraps around the middle interval. The wrap interval has size \(r\), so \(0\le z\le r\). A wrap subtracts \(h-2\), which is \(+2\) modulo \(h\). The total displacement is therefore \(Ns+(N-1)r+2z\equiv N-r+2z\pmod{2N}\). Since the final point is \(-1\) modulo \(2N\),
\[
2z-r\equiv N-1\pmod{2N}.
\]
The absolute value of the least absolute residue here is \(N-1\). Because \(|2z-r|\le r\), it follows that \(r\ge N-1\). Reflection \(J\) conjugates the map to shifts \((h-2-r,h-s)\) modulo the same widths and swaps the endpoints. Applying the bound to the reflected map gives \(r\le N-1\). Thus \(r=N-1\), and the congruence now gives \(z=N-1\). Every interior input in the path wraps, so the first one, \(s\), belongs to \(\{N,\ldots,h-2\}\). The reflected map gives \(h-s\ge N\), and hence \(s=N\).

The condition \(r+s\) odd holds in both track cases. The scaled left shift is even and the scaled right shift is odd, and both modulus lengths are even.

## Recovering the weights and polynomial

If the left band has width two, \(w_{12}=0\) and \(n=N-1\), so \(n\ge2\) and \(h=2n+2\ge6\). The full right shift is \(c\), giving \(c=d=n+1\). If \(k_L=2\), the partial shift is \(a-2\) modulo \(h-2\). The prescribed shift \(N-1=n\) then gives \(a=b=n+2\). This violates both disjuncts of I2, namely \(b+h<a+c\) and \(b<c\). If \(2b-k_L=2\), the partial shift is \(b-2\), giving \(a=3n+2\) and \(b=n+2\). This violates both disjuncts of T4, namely \(a+b<d+h\) and \(b<d\). At \(b=2\) the two cases overlap and the middle shift is zero, excluded by \(r=N-1>0\). The bound \(b<h\) and the switch inequalities exclude any other representatives of the same shifts.

If the right band has width two, \(n=N\), so \(n\ge2\) and \(h=2n\ge4\). Here \(c+d=h+2\) and the partial shift is \(c-2\). The required shift gives \(c=d=n+1\). When \(w_8=0\), the full left shift is \(a\) modulo \(h\), so \(a=b=n\). This violates T3, which says \(d<a\). The extreme \(a=h,b=0\) has shift zero, as well as two zero connectors. When \(w_9=0\), the full shift is \(b\), so \(b=n\) and \(a=3n\). This line satisfies the switch conditions with \(w_8=2n\), \(w_9=0\), and \(w_{12}=2\). The endpoint inequalities follow from \(n+1<2n\), \(n<n+1<3n\), \(b+c<2h\), and \(b+d<a+h\). The four cap weights have gcd one. Odd intersection levels are excluded independently because each crossing contributes one signed monomial.

For the surviving line, write \(n=2m\). The left rotation adds \(n\) modulo \(2n\), and the right return adds \(n-1\) in the middle with both endpoints fixed. The full cycle is
\[
0\to 1\to \cdots\to n-1\to 2n-1\to 2n-2\to\cdots\to n\to 0.
\]
Every boundary component meets rail 14. A left-side component avoiding rail 14 would have to stay on connector 8, but an incoming lane from connector 8 at \(p_1\) exits along connector 10 to rail 14. Its \(p_1\) cap index \(\ell\) stays unchanged across the cap return, and belongs to the outgoing connector-10 range because \(0\le\ell<2n<4n=w_{10}\). On the right, a lane entering from connector 12 at \(p_3\) or \(p_4\) leaves on connector 11 or 13, respectively, since the band width two is smaller than both cap weights. Thus the full odd cycle certifies connectedness.

The cap starts at \(x=m\), ascends through \(n-1\), and then descends from \(2n-1\) through \(n+m\). The initial run makes counterclockwise turns at \(p_1\) on the left and \(p_3\) on the right. After the last crossing of that run the right turn visits both caps counterclockwise. The latter run uses the three-turn left branch with a counterclockwise middle \(p_2\) turn and has a counterclockwise \(p_4\) turn between crossings. In the initial run a left input \(\ell=2x+1\) lies between \(n+1\) and \(2n-1\), and its \(p_1\) cap index \(\ell+2n\) is above the counterclockwise threshold \(a=3n\) and below the connector-10 limit \(4n\). In the latter run \(\ell\ge 3n+1\), so that cap return takes connector 8 at index \(\ell-2n\). This is above the \(p_2\) threshold \(b=n\), and then below the \(p_1\) threshold on return via connector 8. The right inputs in the initial run approach \(p_3\) above its counterclockwise threshold, and the last also passes through connector 12 to \(p_4\) at cap index \(2n+1>d\). The latter run approaches \(p_4\) from connector 13 with cap index at least \(n+1=d\). Before the first crossing of the initial run the incoming deck level is zero. The left incoming levels in that run are \(-2i\), \(0\le i<m\), and its crossing monomials are \(+t^{-1-2i}\). The two-cap right turn makes the incoming level of the next left return \(-n-1\). The latter run leaves \(-t^{-n-3-2i}\), \(0\le i<m\). Hence the pairing in the replay's lift convention is
\[
P(t)=(t^{-1}-t^{-n-3})\sum_{i=0}^{m-1}t^{-2i}.
\]
The supports are disjoint because the lowest degree of the first run is \(-n+1\) and the highest degree of the latter is \(-n-3\). This proves nonvanishing even though \(P(-1)=P(1)=0\).

## Reproduction

The arithmetic replay tests all 5,398,008 permitted shift pairs across even widths 4 through 506. It also tests 37,432,296 shift pairs at eight widths corresponding to 2,002, 2,012, 2,100, and 2,500 intersections, with each partial side represented. The exact arc replay compares all connected width-two tracks through 28 intersections and the predicted polynomial in the four larger samples. The paper argument proves the all-level exclusion. The programs check finite instances.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic notes/arc-width-two.cpp -o /tmp/burau-width-two
/tmp/burau-width-two 506 4004 4006 4024 4026 4200 4202 5000 5002
python3 notes/arc-width-two.py --replay notes/arc-pair-search.py
```

The exact arc replay checks 2,322 right-band and 2,126 left-band connected tracks in the exhaustive prefix. Exactly one track at each positive even level vanishes at \(-1\), and each satisfies the displayed polynomial formula.
