# Lean certificates for exact odd reflection traces

The checker represents a Laurent matrix entry by integer
coefficients in increasing degree after a common shift.
Each of the three reflection matrices is multiplied by
\(t^2\), so a word of length \(n\) has shifted trace
\(t^{2n}\operatorname{tr}(G)\). Lean proves the shift
identity and the soundness of each coefficient calculation.

For a long word, the generator supplies the nine entries of
each prefix product and checks multiplication by one letter
at a time. The final equality with \(t^{2n}\) is checked
separately. The proofs use kernel reduction. Lean constructs
the original nonidentity braid with identity Burau matrix
when the trace equation holds for an odd cyclically reduced
word of length at least three. [Lean certificate](../Proofs/ReflectionTraceCertificate.lean)

The generator's arithmetic only proposes certificate data.
The checked products and trace equality justify acceptance.
The generator can also emit the checked products and a
coefficient inequality for a rejected word.

```sh
lake build Proofs.ReflectionTraceCertificate
(ulimit -s unlimited && lake env leanchecker Proofs.ReflectionTraceCertificate)
python3 -B notes/fold-exact-trace-certificate.py 020 > /tmp/BurauTraceCertificate.lean
lake env lean /tmp/BurauTraceCertificate.lean
```

The short tests use the trace-one palindrome `020` and
the nonconstant trace of `012`. The long positive test is
the 53-letter palindrome formed from
`01201201201020120210201020`, color one, and the reversed
prefix. The long negative test uses the modular survivor
`01201201201212021020121212120210202102012120201212101`.
Lean checked all four generated files. The palindrome
does not supply a nontrivial braid. The checker theorems use
`propext`, `Classical.choice`, and `Quot.sound`.
