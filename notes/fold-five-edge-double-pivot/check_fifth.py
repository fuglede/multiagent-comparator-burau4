"""Cross-check the fifth-root sieve and row-space test against direct evaluations."""

from itertools import product
from pathlib import Path
from sys import argv
from random import Random

from double_pivot import SHAPES, expansion
from residue_filter import ResidueFilter, fifth_residues


def check_finite_field():
    rng = Random(25261)
    p = 101
    roots = tuple(t for t in range(2, p) if pow(t, 5, p) == 1)
    assert len(roots) == 4
    allowed = fifth_residues(Path(argv[1]), 0, len(SHAPES), 0, 1)
    checked = 0
    for shape, (_, _, tokens, _) in enumerate(SHAPES):
        raw = expansion(tokens)
        profiles = []
        for t in roots:
            profiles.append(tuple((slopes, sum(c*pow(t,d,p) for d,c in polynomial) % p)
                                  for slopes, polynomial in raw))
        passing = allowed.get(shape, {})
        cases = [tuple(rng.randrange(10) for _ in range(5)) for _ in range(64)]
        for parity, residues in passing.items():
            cases.extend(tuple(m if m%2 == bit else m+5 for m, bit in zip(r, parity))
                         for r in sorted(residues)[::max(1, len(residues)//3)])
        def numeric(t, profile, exponents):
            return sum(c * pow(-t, sum(s*m for s, m in zip(slopes, exponents)), p)
                       for slopes, c in profile) % p

        for m in cases:
            hit = tuple(n % 5 for n in m) in passing.get(tuple(n % 2 for n in m), ())
            expected = not any(numeric(t, profile, m) for t, profile in zip(roots, profiles))
            assert hit == expected, (shape, m, hit)
            checked += 1
    print('Checked finite-field decisions against exact modes:', checked)


def check_projection():
    rng = Random(725)
    for dim in range(5):
        for _ in range(200):
            r = tuple(rng.randrange(6) for _ in range(5))
            allowed = {tuple(rng.randrange(5) for _ in range(5)) for _ in range(rng.randrange(0, 20))}
            parity = tuple(n % 2 for n in r)
            f = ResidueFilter({parity: allowed})
            origin = tuple(rng.randrange(-50, 50) for _ in range(5))
            base_vectors = [tuple(rng.randrange(-50, 50) for _ in range(5)) for _ in range(dim)]
            if dim > 1 and rng.randrange(2):
                base_vectors[-1] = tuple(5*x+y for x,y in zip(base_vectors[0], base_vectors[-1]))
                base_vectors[-1] = tuple(x-y%5+z%5 for x,y,z in
                                         zip(base_vectors[-1], base_vectors[-1], base_vectors[0]))
            basis = tuple(base_vectors)
            actual = f.allows(r, origin, basis)
            expected = any(tuple((r[i] + origin[i] + sum(c*v[i] for c,v in zip(cs,basis)))%5
                                 for i in range(5)) in allowed for cs in product(range(5), repeat=dim))
            assert actual == expected, (r, origin, basis, actual)
    print('Checked affine residue intersections against direct enumeration:', 1000)


if __name__ == '__main__':
    check_finite_field()
    check_projection()
