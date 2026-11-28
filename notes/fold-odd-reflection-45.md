# Odd reflection words at cyclic length 45

The [length-43 sweep](fold-odd-reflection-43.md) gives the resumable
depth-ten prefix split and exact candidate replay. At length 45 the
1,024 shards covered 130,312,489,957 canonical turn necklaces,
matching the independent Burnside count.

The [shard table](fold-odd-reflection-sweep/length45.tsv) lists the
nonzero counts and every modular survivor at \(t=37\) in
\(\mathbb F_{998244353}\). For all 172 survivors the verifier
checked the indicated canonical prefix and the trace residue. It
then computed the trace over the Laurent ring and multiplied the
Artin Burau matrices of the decoded nonempty free square. Every
Laurent trace differed from one and every Artin matrix differed
from the identity.

Reproduce from the repository root with the length-43 commands,
substituting `45` for the radius and using a fresh
`/tmp/reflection-length45` output directory. The verifier repeats
the 224 exact trace and Artin matrix comparisons and the necklace
enumeration calibration through cyclic length 13. This is an
exact external computation at cyclic length 45.
