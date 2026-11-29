# First-order detection for odd negative unit runs

In the [odd-run setting](exterior-odd-unit-trace.md), the
$t=-1$ test extends to a first-order test with six integer
coordinates and one update per interval. Together with the trace
test at zero, it detects every admissible product of four intervals
with arbitrary positive turn magnitudes and odd negative run lengths.

## First-order matrix data

Write $s=t+1$, $U=QJ$, $S=QJ^3$, and $C=J^4$. Start in the adjusted
Laurent frame used for the specialization. Use the ordered basis
$(w,e_2+\tfrac32w,e_3-2w)$, where $w=(-1,1,1)^{\mathsf T}$.
Right multiply this basis by $I+sF$, where
\[
F=\begin{pmatrix}0&6&-4\\-2&-5/2&0\\-1&0&-5/2\end{pmatrix}.
\]
The constant basis is invertible, so the moving basis is invertible
near $s=0$.

Let $u=(1,-1)$ and $v=(3,-2)$ be rows, and put
$j(x)=(x_2,-x_1)^{\mathsf T}$ for a row $x$.
Set $x=h u+d v$ and $L=\ell_h u+\ell_d v$.
In the moving basis each word has constant and linear matrices
of the following form, with $\epsilon\in\{1,-1\}$.
\[
M_0=\begin{pmatrix}1&\epsilon x\\0&\epsilon I_2\end{pmatrix},\qquad
M_1=\begin{pmatrix}
-2\kappa&\epsilon L\\
2j(x)&\epsilon(\kappa I_2+j(x)x)
\end{pmatrix}.
\]
Substituting the four defining Laurent matrices gives these coordinates.

| Matrix | $\epsilon$ | $h$ | $d$ | $\kappa$ | $\ell_h$ | $\ell_d$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $H$ | 1 | 1 | 0 | 0 | 0 | 0 |
| $U$ | 1 | 0 | 1 | 1 | 0 | 0 |
| $S$ | −1 | 0 | 0 | 2 | 0 | 0 |
| $C$ | 1 | 0 | 0 | 2 | 0 | −3 |

For an outer matrix $X$ and an inner matrix $Y$, let $x,y$ be their
translation rows and let $A=\det\binom{x}{y}$. Write $\epsilon_X$,
$\kappa_X$, and $L_X$ for the other coordinates of $X$, likewise
for $Y$. Multiplying the constant and linear matrices gives
\[
\begin{aligned}
\epsilon_{XY}&=\epsilon_X\epsilon_Y, &
x_{XY}&=x+\epsilon_X y,\\
\kappa_{XY}&=\kappa_X+\kappa_Y-\epsilon_X A, &
L_{XY}&=L_X+\epsilon_X L_Y+
  (A-2\epsilon_X\kappa_X)y+\kappa_Y x.
\end{aligned}
\]
For the lower right block this uses
$j(x)y-j(y)x=-A I_2$. The upper right block uses $xj(y)=A$.
Since $\det\binom{u}{v}=1$, the area in integer coordinates is
$h_Xd_Y-d_Xh_Y$. These formulas give $H^a$ with translation
$a u$ and both $\kappa$ and $L$ zero, including $a=-1$.

The interval $H^a QJ^{2k+1}$ is $H^a U C^p$ when $k=2p$
and $H^a S C^q$ when $k=2q+1$. The interval coordinates are
\[
\begin{array}{c|rrrrrr}
 &\epsilon&h&d&\kappa&\ell_h&\ell_d\\\hline
k=2p& 1&a&1&2p+1-a&(2p+1)a&a-p\\
k=2q+1&-1&a&0&2q+2&(2q+2)a&3q
\end{array}.
\]
In an admissible product $\epsilon=1$. If $h=d=0$, the
specialization is the identity and the first derivative detects
the product whenever one of $\kappa,\ell_h,\ell_d$ is nonzero.

## Every admissible four-interval product

The number of odd $k$ among the four intervals is even. If all
$k$ are even, $d=4$. If all $k$ are odd, $d$ stays zero and
$\kappa=\sum_i(k_i+1)>0$. With two even and two odd $k$,
$d=0$ requires the two parities to alternate around the cycle.
Rotate to start with an even $k$. The condition $h=0$ then
forces the action-ordered weights to be $(b+D,b,c+D,c)$
for some integers $b,c,D$.

Write the corresponding $k$ values as
$(2p_1,2q_1+1,2p_2,2q_2+1)$. Each consecutive even-odd pair
has translation row $W=-D u-v$ and sign $-1$. For a pair
with parameters $(b,D,p,q)$, put $\alpha=2p+1$, $\beta=2q+2$.
Its scalar and upper coordinates are
\[
\kappa_{\rm pair}=\alpha+\beta-D,\qquad
L_{\rm pair}=\bigl(3\beta b+(2\beta-\alpha)D\bigr)u
            +(7q+p+4-D)v.
\]
The area between the two pairs is zero. Thus $\kappa=0$ for the
full product forces
\[
D=p_1+q_1+p_2+q_2+3\ge3.
\]
Under this equality the upper row is
$L_2-L_1+\kappa_2 W$, with $1,2$ denoting the pairs in action
order. Its $v$ coordinate is $6(q_2-q_1)$, so $L=0$ implies
$q_1=q_2=q$. The vanishing $u$ coordinate then requires
\[
(2q+2)(c-b)=(p_2-p_1)D .
\]

The cyclic matching increments from the trace test at zero
are $1-D,\,1+D+c-b,\,1-D,\,1+D+b-c$. Taking the first
and third edges costs $2-2D<0$. It is cheaper than either of
these edges alone, the empty matching, or taking the second
and fourth edges together. The second and fourth increments
sum to $2+2D$, so at most one of them can tie or beat $2-2D$.
Consequently a leading trace cancellation requires that one
of them tie $2-2D$. This means $c-b=\pm(3D-1)$.
Substituting in the equation for the upper row implies
$D\mid 2q+2$. The equality for $D$ gives
$0<2q+2<D$, a contradiction. Therefore the trace or one of
the specialization coefficients detects the product.

## Verification

Lean checks the even-odd pair coordinates, the upper row
under the scalar cancellation, and the divisibility
contradiction. The Laurent replay checks the matrix data and
sample products in exact arithmetic. The examples include
a vanishing leading trace coefficient and scalar with
nonzero upper row, and a vanishing first derivative with
a surviving leading trace coefficient.

~~~sh
python3 -B notes/exterior-odd-unit-jets.py
lake build +Proofs.ExteriorOddUnitJets
lake env leanchecker Proofs.ExteriorOddUnitJets
~~~
