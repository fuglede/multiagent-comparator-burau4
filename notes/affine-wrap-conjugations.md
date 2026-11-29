# Finite-type substitutions in the affine example

The seed is the commutator of the two conjugated half twists in
Theorem 4.1 of Bapat and Queffelec. The replay first verifies its
identity matrix over the four-dimensional affine Laurent representation.
It also checks the same word with a factor \(\varepsilon q^k\) on
one wrap entry and the reciprocal factor on its opposite entry.
Among \(|k|\le 18\) and \(\varepsilon=\pm1\), the identity occurs
at \(k=0,\varepsilon=1\). [Theorem 4.1](https://arxiv.org/html/2409.00144v1#S4)

For each cyclic rotation of the affine labels, send the first three
labels to the ordinary Artin generators. Replace the fourth by
\(u\sigma_2u^{-1}\), where \(u\) is a reduced word in the two
folding generators \(a=\sigma_3\sigma_1^{-1}\) and
\(b=\sigma_2a\sigma_2^{-1}\). Each spelling defines a four-strand
braid whose integral Burau matrix can be checked independently.

For rank-one updates \(I+vf\) and \(I+wg\), the commutator
can vanish only if \(v,w\) are parallel or \(f(w)=g(v)=0\).
Indeed the difference between the products in the two orders
is \(f(w)vg-g(v)wf\). The `P` test checks parallel axes and the
`O` test checks \(f(w)=0\). Both are tested at \(t=-2\) over the
field of order 2147483647 and at \(t=37\) over the field of order
998244353. Each braid generator and its inverse have well-defined
invertible specializations. At both values the axis of each update
has eigenvalue different from one, so a parallel pair cannot trigger
the `O` test. Thus either necessary condition survives both screens.

The retraction to three strands sends the wrap substitution to
\(\sigma_2\) for every \(u\). The replay verifies the resulting
fixed three-strand images for all four rotations with the faithful
Artin action. It then reduces the remaining word in the rank-two
free folding group. An empty reduced word certifies that the
four-strand braid is trivial. The replay also compares sixteen
fold decompositions with direct integral Artin products and
matches 212 direct finite-field pairing tests at depths zero
through three.

| Conjugator lengths | Reduced conjugators | `O` hits | `P` hits |
| --- | ---: | ---: | ---: |
| 0–12 | 1,062,881 | 2,914 | 2,914 |
| 13–15 | 27,634,932 | 5,832 | 5,832 |
| 16–18 | 746,143,164 | 69,984 | 69,984 |

Each of the 157,460 hits has empty reduced folding word.
The table counts reduced conjugators before applying all four
rotations. The C++ traversal count includes prefixes below the
requested minimum. The candidate lists are unique, with the
following SHA-256 values after sorting in the C locale.

| Upper length | SHA-256 |
| --- | --- |
| 12 | `9af93b50cac612b44320f4fcdd93715253797ea7e113d5f9d30874cdb9e07165` |
| 15 | `223bd4b8a9b964dc255332faa74f7bae2558ec1b26b72444b6507e875d899b2a` |
| 18 | `f8937e8e3ca9ae04fca7e596e33f9dd01726ee82927010694ce338abeb8e7be8` |

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread \
  notes/affine-wrap-conjugations/search.cpp -o /tmp/affine-wrap
/tmp/affine-wrap 12 > /tmp/affine-wrap-12.txt
/tmp/affine-wrap 15 13 > /tmp/affine-wrap-15.txt
/tmp/affine-wrap 18 16 > /tmp/affine-wrap-18.txt
python3 -B notes/affine-wrap-conjugations.py /tmp/affine-wrap \
  /tmp/affine-wrap-12.txt /tmp/affine-wrap-15.txt /tmp/affine-wrap-18.txt
~~~

This is a bounded exact exclusion for the fixed affine spelling,
the four rotations, and the stated class of wrap substitutions.
