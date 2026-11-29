# A joining arc crossing one test arc once

Let \(\alpha,\beta\) be a pair with four distinct endpoints
and positive geometric intersection. Suppose there is an
arc \(\gamma\) joining an endpoint of \(\alpha\) to an endpoint
of \(\beta\), disjoint in its interior from \(\beta\) and meeting
\(\alpha\) at most once in the interior. Their integral Burau
pairing is nonzero. With zero interior crossings this is the
[shared-face argument](arc-cross-face.md).

## The remaining one-crossing model

As before, normalize \(\gamma,\beta\) to the middle and
third standard arcs. Name the standard half twists \(X,Y,Z\).
The first arc has endpoints \(p_1,p_2\), with \(p_2\) also
an endpoint of \(\gamma\). The two segments from \(p_2\) to the
interior crossing make a simple closed curve. At the crossing,
the other two rays belong to the same side of the curve.
Thus the endpoints \(p_1,p_3\) lie on the same side.

Cap the disk boundary to obtain the sphere with four marked
points. Its branched torus double cover identifies an arc with
a primitive slope. If the one crossing is minimal on the
sphere, the two lifts intersect geometrically three times,
two lifts of the interior crossing and one common branch
point. Straightening on the pillowcase realizes the primitive
slopes simultaneously and shows the absolute homological
intersection is also three.
[Futer and Guéritaud, §3.1](https://arxiv.org/abs/math/0610775)

This absolute intersection is one if the Burau pairing of
\(\alpha,\beta\) vanishes. Indeed the modular action
at \(t=-1\) is the homology action on the capped double cover.
In the standard basis the first and third twists are the same
primitive upper shear. The conjugated first twist for
\(\alpha\) commutes with that shear under the vanishing
hypothesis. Its primitive axis vector must therefore be
\(\pm(1,0)\), whose intersection with the middle slope has
absolute value one. The quotient from the reduced coordinates
is \((x_1-x_3,x_2)\), as checked in
[Specialization.lean](../Proofs/Specialization.lean).

The crossing is consequently removable on the capped sphere.
If the bounded side of the two-segment curve were empty of
punctures, it would already be removable in the disk. Thus
the bounded side contains all three other punctures. The
capping disk lies on the empty side. The two arcs and the
marked points have two mirror configurations, distinguished
by the orientation of the crossing. Matching the two-segment
curve, its two attached tails, and the complementary surfaces
gives one orbit per orientation. Reversing the disk
orientation reverses the Laurent deck variable and preserves
vanishing.

Use the model \(r(\alpha_0)\), with \(r=X^{-1}E\),
\(E=(ZY)^3\) and \(\alpha_0\) the first standard arc.
This is the image of \(\alpha_0\) under the disk twist
\(X^{-1}EX\) around \(p_1,p_3,p_4\). Draw its boundary as the
boundary of the complement of a thin stem from \(p_2\)
to the outside, meeting \(\alpha_0\) and \(\gamma\) once each.
The annular twist introduces at most one interior crossing.
The exact matrices of the model half twist and \(Y\) fail
the braid relation, so the two arcs cannot be interior
disjoint. Its modular slope has absolute intersection one,
placing the model in the required configuration. The model
is disjoint from the third arc since both \(X\) and \(E\)
preserve that arc.

## Finite possibilities for an orthogonal image

Scale \(\rho(r)e_1\) by the Laurent unit \(-t\) to obtain the
model column \(x_0\). Put
\[
s=t+t^{-1},\quad f=1+t^{-1}+t^{-2},\quad
k=1+t^3-t^4,\quad z_0=1-t+t^3,\quad
v=(f,1+t^{-1},1)^{\mathsf T}.
\]
The exact model calculation gives
\(x_0=k e_1+t^3(t-1)v\), and its first entry is \(z_0\).

Write the first test arc as \(g(r(\alpha_0))\) with \(g\)
preserving the middle arc. The eigenvalue of \(\rho(g)\)
on the middle axis is a Laurent unit \(\lambda\) of norm
one. As in the shared-face calculation, commutation with the
third twist and the fixed middle covector equation imply
\[
x=\lambda^{-1}\rho(g)x_0=k e_1+qv.
\]
The first coordinate is \(z=k+fq\). The model norm
\(x^*Jx=-(1+t)\) gives
\[
N(k)+sN(z)=1+s,qquad N(p)=p\bar p.
\]
Indeed subtracting \(N(k)\) from the model norm divided by
\(-(1+t)\) gives \((1+t^{-2})\) times
\(\bar k q+t^2 k\bar q+\bar f q\bar q\).
The same expression times \(f\) is \(N(z)-N(k)\).
The identity \(sf=(1+s)(1+t^{-2})\) gives the formula.

Substituting \(k\) forces
\[
N(z)=3-(t+t^{-1})-(t^2+t^{-2})+(t^3+t^{-3}).
\]
Its constant coefficient is three, so \(z\) has exactly
three coefficients of magnitude one. Its width is three.
The other coefficients give the two shapes
\(1-t+t^3\) and \(1-t^2+t^3\), up to sign and a power of
\(t\). In addition \(z\equiv k\pmod f\). At \(t=2\)
modulo seven, \(k\) and the first shape vanish and the
second shape survives. At \(t=4\) modulo seven the first
shape and \(k\) have the same nonzero value. It follows
that \(z=t^{3m}z_0\) with positive sign. The power formula
for \(E\) then shows that \(h=E^m g\) preserves the line
of \(x_0\) in the representation.

## The stabilizer of the model line

The isometry \(\rho(h)\) preserves the middle axis and the
line of \(x_0\). Their pairing is nonzero, so the two axis
eigenvalues agree. Denote that Laurent unit by \(\lambda'\).
On the perpendicular line the eigenvalue \(\mu\) is also a
Laurent unit by the determinant. Thus
\[
\rho(h)=\lambda'\bigl(I+(\nu-1)P\bigr),\qquad
\nu=\mu/\lambda',
\]
where \(P\) projects onto the common perpendicular. With
\(U=(e_2,x_0)\), it is \(I-U(U^*JU)^{-1}U^*J\).
Direct matrix calculation gives its second-row,
first-column entry
\[
P_{21}=-\frac{(t-1)(t+1)(t^2-t+1)}{G(s)},
\qquad G(s)=s^4-s^3-4s^2+5s+1.
\]
The polynomial \(G\) changes sign from \(-3\) to \(-2\).
Therefore the denominator has a root at a real \(t_0<-1\),
via \(t_0+t_0^{-1}=s\), and the numerator there is
nonzero. A Laurent matrix has no pole at this point.
Consequently \(\nu(t_0)=1\), forcing the Laurent unit
\(\nu=1\). The whole matrix \(\rho(h)\) is scalar.

The cabled stabilizer is faithful, so a scalar image makes
\(h\) central in that stabilizer. Its annular quotient has
presentation \(\langle a,b\mid (ab)^2=(ba)^2\rangle\).
The square of \(ab\) is central and quotienting by it
gives \(\mathbb Z*C_2\), which has trivial center.
The image of the full four-strand twist generates this
annular center. Lifting back, every central element is a
product of powers of that full twist and the internal
middle half twist. Only the full-twist component can have
scalar Burau image. Hence \(h\) fixes every arc.
[González-Meneses and Wiest, §5](https://www.numdam.org/article/ASENS_2004_4_37_5_729_0.pdf)

The first test arc is therefore \(E^{-m}r(\alpha_0)\)
up to isotopy, disjoint from the third arc. This contradicts
the geometric intersection. The argument also applies with
the test arcs exchanged and when the joining arc is obtained
by crossing a common edge of two endpoint faces.

This is a paper argument. The companion exact replay
checks the model column and braid relation, the norm and
residue calculations, the projector entry, and 33 signed
powers of the disk twist.

The exterior face lies below the horizontal gap between the two
left cap rails. Reading this face and edge adjacency from the
ribbon graph, the census through 20 crossings finds 93 balanced
tracks whose four endpoint faces and exterior face are distinct.
Of these, 45 have adjacent faces for endpoints of different arcs,
so a joining arc crosses a single edge.

~~~sh
python3 -B notes/arc-joining-one-crossing.py
~~~
