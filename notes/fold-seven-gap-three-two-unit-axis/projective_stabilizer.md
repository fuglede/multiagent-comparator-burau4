# Projective stabilizer of a simple connector projection

In the normalized Laurent reflection frame put
\(P=S(T_{a_1}S)\cdots(T_{a_r}S)\) with \(r\) simple arcs and
\(T_i=A^iTA^{-i}\). If \(r\ge2\), the projection \(v\) of \(Pe_1\)
into the last two coordinates has trivial projective stabilizer in
\(\langle A,T\rangle\). For \(r=0,1\), the projection has a coordinate
line and its stabilizer is \(\langle A\rangle\).

At \(z=1\) all phases become identity. With \(B=TS\) at this value,
\((B-I)^3=0\) and the binomial expansion gives
\(v(1)=(1-r^2,r(r+1))^{\mathsf T}\). This is nonzero and is on neither
eigenline of \(T(1)\), whose slopes are \(-1,-1/2\). If a vertex
element \(L\) preserves the line of \(v\), its plane eigenvalue lies
in the Laurent fraction field. It and its inverse are integral over
the Laurent ring by the characteristic polynomials of \(L,L^{-1}\).
Since the Laurent ring is integrally closed, the eigenvalue is a
Laurent unit, namely a signed monomial. The second eigenvalue is
also a signed monomial by the determinant. At \(z=1\) a vertex
word specializes to \(I\) or \(T\) according to parity. Since
\(v(1)\) is on neither eigenline of \(T(1)\), the word \(L\) is even.

Conjugate a nonidentity even element to a cyclically reduced form
in \(\mathbb Z*C_2\). If it is not \(A^m\), it has the form
\(A^{m_1}T\cdots A^{m_k}T\) with even \(k\ge2\) and every \(m_i\ne0\).
On the plane, each entry of \(T\) has highest degree one. Its lower
degree is \(-1+\mathrm{row}-\mathrm{column}\), and in the trace the
row and column offsets telescope. Thus the upper and lower trace
degrees are \(k+\sum\max(m_i,0)\) and \(-k+\sum\min(m_i,0)\).
Each leading path is unique. The trace therefore has span
\(2k+\sum |m_i|\ge6\).

At the high endpoint the state in the first plane coordinate is
chosen exactly for positive \(m_i\). The relative next coefficient
is \(k-\#\{i:|m_i|=1\}\), from one next coefficient of \(T\) or
one flip of a unit state. If all powers are units, the relative
coefficient two degrees below the high endpoint is \(-c\), where
\(c\) counts transitions from the second plane state to the first
in the unique leading path. Indeed the original states contribute
\(\binom{k}{2}+k-c\), one state flip with one next coefficient
contributes \(-k^2\), and two flips contribute \(\binom{k}{2}\).
All signs follow from the high coefficient of \(T\) being negative
in the first plane row and positive in the second. Thus a trace
with at most two monomials forces all powers to be units with the
same sign. This restricts the cyclic word to \((A T)^k\) or
\((A^{-1}T)^k\).

The plane eigenvalues of \(A T\) are \(-z^2,z^{-1}\), and those
of \(A^{-1}T\) are \(z,-z^{-2}\). They and all their positive
powers are distinct over the Laurent fraction field. Hence the
eigenlines of those cyclic words coincide with those of the
respective base matrices and specialize to the eigenlines of
\(T(1)\) on any integral vector nonzero at \(1\). A vertex
conjugator specializes to \(I\) or \(T\), so cannot change this
conclusion about the line types. If the cyclic word is instead
\(A^m\), its eigenlines specialize under the conjugator to the
coordinate lines or their \(T(1)\)-images of slopes
\(0,\infty,-2/3,-3/4\). For \(r\ge2\), the slope of \(v(1)\) is
\(-r/(r-1)<-1\), outside all the possibilities. For \(r=0,1\),
direct calculation gives the coordinate line and the existing
[plane stabilizer theorem](../fold-three-reflection-gaps.md) applies.

The [projective stabilizer controls](check_projective.py) check exact
coefficient counts for 4,368 cyclic plane words and the connector
specialization for eleven lengths. The leading-coefficient proof
applies to arbitrary lengths and powers.
