# Exact arc-pair calibration

The replay verifies a five-strand zero and reproduces Fullarton–Shadrach's four-strand minimum norms and multiplicities at each even intersection level from 2 through 20. It finds no four-strand zero in that prefix. An optional probe of 57 arcs near a low-norm family above the published limit of 2,000 also finds no zero. [Bigelow, §3](https://arxiv.org/pdf/math/9904100#page=6) · [Fullarton–Shadrach v2, §§4–5](https://arxiv.org/pdf/1610.04648v2#page=9)

```sh
python3 notes/arc-pair-search.py
python3 notes/arc-pair-search.py --extension
python3 notes/arc-pair-search.py --bound 42
```

The script uses integer Laurent coefficients and no third-party Python dependencies. The optional `--bound` sets the maximum intersection for the exhaustive prefix and defaults to 20. The paper proves the normal-form criteria and gives geometric examples. The numerical certificates here are exact computations using those criteria.

## Bigelow's five-strand calibration

The braids \(\psi_1,\psi_2\) in §3 send the depicted arcs \(\alpha,\beta\) to the straight \(q_4\)-to-\(q_5\) arc and the straight \(p_0\)-to-\(q_5\) arc, respectively. In the coordinates defined by \(\psi_1\), the first arc is therefore the straight cut between \(q_4,q_5\), and the second is the image of the standard based arc under \(\psi_1\psi_2^{-1}\). The action convention uses products of column operators with the rightmost operator acting first. On clockwise meridians based by stems from below, a positive Artin generator sends \(m_i\) to \(m_i m_{i+1}m_i^{-1}\) and \(m_{i+1}\) to \(m_i\). The shortest conjugator \(w\) in the image \(w m_2 w^{-1}\) of \(m_5\) records the new based arc followed by the reverse of the standard arc to \(q_2\). Multiplication of \(w\) on the right by a power of \(m_2\) changes only the winding at the truncated endpoint. [Bigelow, §3 and Figure 3](https://arxiv.org/pdf/math/9904100#page=6)

Truncate the punctures and cut along the straight arc joining \(q_4\) to \(q_5\). This cut joins two boundary components, so its complement is connected. Reattaching the cut gives the free product of the cut-surface group and a free generator \(u=m_4\) that crosses the cut once. The cut-surface group has based meridians \(m_1,m_2,m_3,v=m_4m_5\), where \(v\) goes around the grouped punctures. Thus substitute \(m_5=u^{-1}v\) and freely reduce. The number of occurrences of \(u^{\pm1}\) is the geometric intersection number. One way to see this is to use the tree dual to the lifts of the cut in the universal cover. A path realizing the arc must traverse the edges of the reduced path in this tree. Taking geodesic representatives of the two arcs gives a lift of the test arc which crosses each separated lift of the cut at most once, and therefore realizes that reduced path. Both the standard closing arc to \(q_2\) and winding around \(q_2\) stay on the cut surface, so they do not change the count.

The deck steps of \(u,m_1,m_2,m_3\) are 1 and the deck step of \(v\) is 2. With exponent zero at the crossing of a positive \(u\) starting on level zero, a letter \(u\) at level \(k\) contributes \(+t^k\) and \(u^{-1}\) contributes \(-t^{k-1}\). The other letters only change levels. There are 50 crossings. The numbers of terms at successive exponents are \(2,4,6,8,10,8,6,4,2\), matching the printed uncancelled terms after a common deck shift of three. The coefficients all cancel.

The program also replays the exact factored commutator printed in §3. The paper calls it a word of length 120. Expanding the printed factors gives 122 signed Artin letters, and performing both immediate inverse-pair cancellations gives 118. The intermediate expansion after one cancellation has length 120. The resulting unreduced \(5\)-by-\(5\) Laurent matrix is the identity. The block is \(\bigl(\begin{smallmatrix}1-t&1\\t&0\end{smallmatrix}\bigr)\), as used in the sum-zero description in `Statement.lean`, hence the reduced action is also the identity. Independently, the braid moves the tuple \((1,(1\;2),(1\;2),(1\;2),(0\;1))\) under the Artin substitution action on \(S_3^5\). In the program's convention the three points are 0, 1, and 2, and the output is \((1,(0\;1),(1\;2),(0\;2),(0\;1))\). This certifies nontriviality without expanding the action of the entire commutator on a free-group generator. [Bigelow, §3 p. 403](https://arxiv.org/pdf/math/9904100#page=7)

## Four-strand representatives

Fix the horizontal arc \(\alpha\) from \(p_1\) to \(p_2\). The test arc joins \(p_3\) to \(p_4\), with the start and end chosen as in §3.3. An odd geometric intersection count cannot give a zero because each crossing adds a single signed monomial. For positive even intersection count \(n\), the script enumerates integer weights for the boundary of a regular neighborhood of the test arc on the universal track in Figures 3 and 5. Let \((a,b,c,d,h)=(w_0,w_1,w_2,w_3,w_{14}/2)\). The first two weights are even and the next two odd, as specified in the prose before the divisibility display. The script uses the switch equalities and the unsimplified nonnegativity, initial and terminal inequalities. It also checks the gcd condition. The abbreviated Case II list says \(b<c\), but under \(h=a-b\) the first disjunct of the original I2 becomes \(a<a+c\), which follows from \(c>0\). Using the unsimplified conditions reproduces the published multiplicities. [Fullarton–Shadrach v2, §§3.3–4](https://arxiv.org/pdf/1610.04648v2#page=8)

The geometric count from Corollary 4.3 is \(n=(a+b)/2-\min(b,a+b-h)\). Some rail must have weight zero to avoid the outer component described in §4. That leaves \(w_8=0\), \(w_9=0\), or \(w_{12}=0\). The finite loops in the implementation follow these cases.

- If \(w_8=0\), then \(a+b=h=2n\) and I1 and T1 give \(c,d<2n\).
- If \(w_9=0\), then \(a-b=h=2n\) and again \(c,d<2n\). T4 gives \(b<d\), including its first disjunct \(a+b<d+h\), which here gives \(2b<d\).
- If \(w_{12}=0\), then \(h=c+d\). When \(a\ge h\), the minimum uses \(b\), so \(a=b+2n\). T4 gives \(b<d\), and \(a\ge c+d\) then gives \(c<2n\). I2 gives \(d<2n\) directly or gives \(b<c\), which implies \(d\le a-c<2n\). When \(a<h\), the minimum uses \(a+b-h\), so \(a+b=2h-2n\) and \(b>h-2n\). I2 gives either \(b+d<a\) or \(b<c\), each forcing \(d<2n\). T4 gives either \(a+b<d+h\) or \(b<d\), each forcing \(c<2n\).

The three streams can overlap, so each weight tuple is tested once. The lane model places \(w_i\) parallel strands on rail \(i\). At a switch, the left and right bundles concatenate in the order drawn in Figure 5. The program starts at the center of the \(p_3\) cap, follows its boundary component, and rejects weights if this component leaves other lanes unused. The arc itself follows the resulting lane path to the center of the \(p_4\) cap. A clockwise peripheral loop contributes one positive deck step. Only rails 0 and 1 cross \(\alpha\), and the relative order of their crossing and deck step is read from Figure 3. Adjacent opposite crossings at the same exponent bound empty bigons. Removing such pairs leaves the coefficients unchanged. The script checks that the remaining count agrees with the geometric count in Corollary 4.3 for every connected representative. [Fullarton–Shadrach v2, Figures 3, 5–8 and Corollary 4.3](https://arxiv.org/pdf/1610.04648v2#page=7)

| Intersections | Eligible weights | Connected arcs | Min. coefficient \(\ell^1\) norm | Multiplicity | Zeros |
|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 5 | 2 | 5 | 0 |
| 4 | 54 | 37 | 4 | 37 | 0 |
| 6 | 174 | 115 | 6 | 115 | 0 |
| 8 | 428 | 289 | 6 | 20 | 0 |
| 10 | 828 | 561 | 8 | 86 | 0 |
| 12 | 1,388 | 915 | 8 | 30 | 0 |
| 14 | 2,282 | 1,531 | 8 | 18 | 0 |
| 16 | 3,416 | 2,331 | 8 | 24 | 0 |
| 18 | 4,682 | 3,069 | 8 | 6 | 0 |
| 20 | 6,616 | 4,459 | 8 | 24 | 0 |

All minima and multiplicities agree with §5. The counts of eligible weights and connected arcs are from this replay. The optional bound of 42 also reproduces all 21 rows of the published table. [Fullarton–Shadrach v2, §5](https://arxiv.org/pdf/1610.04648v2#page=14)

## Exterior endpoints and a three-strand exclusion

If one endpoint of an essentially intersecting pair lies on the exterior face of the union of the two arcs, the pairing cannot vanish. To see this, draw a path from that endpoint to the outer boundary, with interior disjoint from both arcs, and fill its marked point. Extend the incident test arc along this path to the boundary. Its geometric intersection with the other test arc stays the same. Any new unpunctured bigon would have both corners on the original arcs. The filled point cannot lie in its interior, since the path to the outer boundary misses all of its sides. This would make the original bigon empty too. The same argument permits one to first remove any empty bigons while keeping the path disjoint. The loops between consecutive crossings have winding zero about the filled point because they avoid the path from that point to the boundary. The deck differences and crossing signs therefore remain the same, up to a common normalization. After relabeling and exchanging the two arcs if required, this is the boundary-to-puncture case of Bigelow's three-strand test. Three-strand faithfulness excludes zero.

In particular \(w_1=0\) forces \(w_5=w_8=w_9=0\) by the switch equations and nonnegativity. The carried arc leaves the rail around \(p_2\) unused, so a downward slit from \(p_2\) to the outer boundary misses both test arcs. Every such track is excluded from the zero search at every intersection level. The replay still checks these tracks to preserve the published calibration counts. [Bigelow, Theorem 1.4](https://arxiv.org/pdf/math/9904100#page=3) · [Fullarton–Shadrach v2, Figures 3 and 5](https://arxiv.org/pdf/1610.04648v2#page=7)

There is also a direct norm formula for the connected \(w_1=0\) tracks. Here \(a=h=2n\). A lane on rail 14 going left makes one turn about \(p_1\) and returns on rail 14 going right at the same relative lane index. Write \(k=w_{12}=c+d-h\). The right side has weights \(w_{11}=2c-k\) and \(w_{13}=2d-k\). With the zero-based lane index \(\ell\) measured from the left of the direction of travel, the right return from rail 14 to itself is

\[
R(\ell)=
\begin{cases}
\ell & 0\le \ell<k\ \text{or}\ 2h-k\le\ell<2h,\\
\ell+2c-2k & k\le\ell<2d-k,\\
\ell-2d+2k & 2d-k\le\ell<2h-k .
\end{cases}
\]

The first return block goes through the \(p_4\) cap and takes rail 12 to the \(p_3\) cap before returning. The last block goes in reverse cap order. These are the end blocks because \(k<c,d\), by I1 and T1. In the two middle blocks the lane takes only the \(p_4\) cap or only the \(p_3\) cap. The shifts there are the respective differences \(w_{11}-w_{12}\) and \(-w_{13}+w_{12}\) from joining the small-rail bundles. When \(k>0\), its evenness gives at least four fixed indices and hence at least four oriented return cycles. Two cycles are possible for a single unoriented component, one in each direction, so the track is disconnected.

When \(k=0\), \(R(\ell)=\ell+2c\) modulo \(2h\). Every component meets rail 14 in this case. Since the left return is the identity, there are \(\gcd(2c,2h)\) oriented return cycles, two for each component. The track is connected exactly when \(\gcd(c,h)=1\). For even \(n\), the case \(w_1=0\) therefore has \(\varphi(2n)\) connected representatives, where \(\varphi\) is Euler's totient.

Along the test arc of such a representative, there is exactly one right peripheral loop between successive left peripheral loops. Both change the level by one in absolute value, so the levels on arrival at successive left loops have the same parity. A clockwise left loop at incoming level \(j\) contributes \(-t^j\), and a counterclockwise left loop contributes \(+t^{j-1}\). These have the same sign at \(t=-1\). It follows that \(|P(-1)|=n\) and \(\|P\|_1=n\). The replay checks the totient count in its exhaustive levels and checks the norm formula for every connected \(w_1=0\) track it visits.

The norm statement extends to the entire subfamily with \(w_8=w_{12}=0\), so \(h=a+b=c+d=2n\). The left return now adds \(2a\) modulo \(2h\). The first \(2b\) lanes use the \(p_2\) cap and add \(2a\), while the last \(2a\) lanes use the \(p_1\) cap and subtract \(2b\). The right return still adds \(2c\). The same cycle argument gives connectedness exactly when \(\gcd(a+c,h)=1\). There is one left and one right turn per crossing cycle. If the left turn uses \(p_2\), its two possible contributions at incoming level \(j\) are \(+t^{j+1}\) and \(-t^j\), again giving the common sign \(-(-1)^j\) at \(-1\). Thus \(|P(-1)|=\|P\|_1=n\) throughout this larger subfamily.

In this case the initial and terminal conditions reduce to \(c>b\). For example I2 becomes \(2b<c\) or \(b<c\), and T3 becomes \(h-c<a=h-b\). The other tests hold from those inequalities and \(a,c,d>0\). Put \(u=c-b\). Connectedness is \(\gcd(u,h)=1\), and \(u\) ranges over the units \(1\le u<h\). Each unit \(u\) is odd and has \((h-u+1)/2\) choices of even \(a\) in \(u<a\le h\). Pairing \(u\) and \(h-u\) gives \((h+2)\varphi(h)/4=(n+1)\varphi(n)\) connected representatives for each positive even \(n\). The replay checks both totient formulas and the norm on the exhaustive prefix.

The other two-case overlap, \(w_9=w_{12}=0\), also has \(h=a-b=c+d=2n\). Leftward rail 14 goes through rail 10 to the \(p_1\) cap at index \(\ell+2b\). If \(\ell+2b<2h\), the return goes back by rail 10. Otherwise it goes by rail 8 to the \(p_2\) cap and returns via \(p_1\) before taking rail 10. The output index in the second case is \(\ell+2b-2h\). Thus the left return adds \(2b\) modulo \(2h\), and the right return adds \(2c\), giving connectedness exactly when \(\gcd(b+c,h)=1\).

A left return of the second type makes a counterclockwise \(p_1\) turn, a \(p_2\) turn, and a clockwise \(p_1\) turn. At incoming level \(j\), the first term is \(+t^{j-1}\). If the \(p_2\) turn is clockwise, its term \(+t^j\) cancels the last \(p_1\) term \(-t^j\). If it is counterclockwise, its term \(-t^{j-1}\) cancels the first term and leaves the last term \(-t^{j-2}\). Both surviving terms evaluate to \(-(-1)^j\) at \(-1\), as does the one-turn case. The left part changes parity by one in either case. There is one right turn between left crossings, so the common sign persists. This gives \(|P(-1)|=\|P\|_1=n\) here as well.

The inequalities now reduce to \(b<d\). In particular T4 gives \(2b<d\) or \(b<d\), and \(b<d=h-c\) implies the second disjunct \(a+c<2h\) of I3. For each unit \(u=b+c\) modulo \(h\) there are \((u+1)/2\) odd choices of \(c\) with \(1\le c\le u\). Summing as before gives \((n+1)\varphi(n)\). The two families overlap in the \(w_1=0\) subfamily and give \(2n\varphi(n)\) connected representatives in total. Thus a zero must have exactly one of \(w_8,w_9,w_{12}\) equal to zero. The replay verifies both family counts and norms on its exhaustive levels.

## Probe above 2,000 intersections

For five members of the arithmetic weight ray in Example 5.3, vary each of \(a,c,d\) independently by \(-2,0,2\), and vary \(b\) by the negative change in \(a\). Keep \(h=a+b\), so the weights stay in Case I and keep their geometric intersection level. This searches a small neighborhood of a known low-norm ray at intersection counts above the paper's exhaustive bound.

| Intersections | Eligible weights | Connected arcs | Min. coefficient \(\ell^1\) norm | Multiplicity | Zeros |
|---:|---:|---:|---:|---:|---:|
| 2,004 | 18 | 12 | 10 | 2 | 0 |
| 2,010 | 17 | 10 | 10 | 2 | 0 |
| 2,148 | 18 | 13 | 10 | 2 | 0 |
| 3,048 | 18 | 12 | 10 | 2 | 0 |
| 3,648 | 17 | 10 | 10 | 2 | 0 |

These are sampled neighborhoods. The exhaustive checks here end at 42. [Fullarton–Shadrach v2, Example 5.3](https://arxiv.org/pdf/1610.04648v2#page=14)
