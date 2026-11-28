"""Control checks for the exact solver optimizations."""

from collections import Counter, defaultdict
from pathlib import Path
from sys import argv
from random import Random

from double_pivot import SHAPES, expansion, pairing_from_modes, specialize_residues
from five_edge_powers import S, possible_lattice, restrict_scalar
from remove_trivial_factors import remove_content, remove_factors
from residue_filter import ResidueFilter, fifth_residues


def verify_affine_restriction():
    rng = Random(826347)
    for _ in range(1000):
        ambient = rng.randrange(1, 6)
        rank = rng.randrange(ambient + 1)
        terms = {(tuple(rng.randrange(-2, 3) for _ in range(ambient)), rng.randrange(-5, 6)):
                 (rng.choice((-3, -2, -1, 1, 2, 3)),) for _ in range(60)}
        origin = tuple(rng.randrange(-5, 6) for _ in range(ambient))
        basis = tuple(tuple(rng.randrange(-5, 6) for _ in range(ambient)) for _ in range(rank))
        assert restrict_scalar(terms, origin, basis) == S['restrict'](terms, origin, basis)
    print('Checked affine substitution against the original implementation: 1000')


def verify_positive_controls():
    profiles = fifth_residues(Path(argv[1]), 0, len(SHAPES), 0, 1)
    counts = Counter()
    residues = (0,)*5
    for shape, (_, _, tokens, _) in enumerate(SHAPES):
        raw = expansion(tokens)
        assert not pairing_from_modes(raw, residues)
        raw, _, _ = remove_content(raw)
        assert not pairing_from_modes(raw, residues)
        terms = specialize_residues(raw, residues)
        lattice = possible_lattice(terms, residues, (), counts, 6, ResidueFilter(profiles[shape]), True)
        assert lattice is not None, (shape, counts)
        origin, _ = lattice
        assert not pairing_from_modes(raw, tuple(6*k for k in origin))
    print('Recovered Laurent zero with powers allowed to vanish:', len(SHAPES), dict(counts))


def verify_factor_identity():
    def reconstruct(raw, factors, scalar):
        modes = defaultdict(Counter)
        for slopes, polynomial in raw:
            for degree, coefficient in polynomial:
                for ds, cs in scalar:
                    modes[slopes][degree+ds] += coefficient*cs
        for i in factors:
            next_modes = defaultdict(Counter)
            for slopes, coefficients in modes.items():
                raised = slopes[:i] + (slopes[i]+1,) + slopes[i+1:]
                for degree, coefficient in coefficients.items():
                    next_modes[slopes][degree] -= coefficient
                    next_modes[raised][degree] += coefficient
            modes = next_modes
        return {(slopes, degree): coefficient for slopes, polynomial in modes.items()
                for degree, coefficient in polynomial.items() if coefficient}

    scalars = Counter()
    for _, _, tokens, required in SHAPES:
        raw = expansion(tokens)
        quotient, scalar, scale = remove_content(raw)
        primitive, factors = remove_factors(quotient, required)
        reconstructed = reconstruct(primitive, factors, scalar)
        assert reconstructed == {(slopes, degree): scale*coefficient for slopes, polynomial in raw
                                 for degree, coefficient in polynomial}
        scalars[tuple(int(c) for _, c in scalar)] += 1
    print('Verified exact polynomial factor identities:', len(SHAPES), dict(scalars))


if __name__ == '__main__':
    verify_affine_restriction()
    verify_factor_identity()
    verify_positive_controls()
