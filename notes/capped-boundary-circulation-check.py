"""Compare native circulation bases with the independent deletion solver."""

from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from runpy import run_path

deletions = run_path(str(Path(__file__).with_name('capped-boundary-deletions.py')))
lattice_key, spans = deletions['lattice_key'], deletions['affine']['lies_in_span']
decode = {'-': -1, '.': 0, '+': 1}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('patterns', type=Path)
    parser.add_argument('lattices', type=Path)
    args = parser.parse_args()
    data = defaultdict(list)
    for line in args.lattices.read_text().splitlines():
        pattern, *vectors = line.split()
        data[pattern].append(tuple(tuple(decode[c] for c in vector) for vector in vectors))

    patterns = args.patterns.read_text().split()
    assert len(set(patterns)) == len(patterns) and set(data) <= set(patterns)
    exact = equivalent = 0
    for pattern in patterns:
        colors = tuple(map(int, pattern))
        zero = (0,)*len(colors)
        old = {lattice_key(*space): space[1] for space in deletions['deletion_lattices'](colors)}
        native = {lattice_key(zero, basis): basis for basis in data[pattern]}
        assert len(native) == len(data[pattern])
        if old.keys() == native.keys():
            exact += 1
        else:
            for source, target in ((old, native), (native, old)):
                for key, basis in source.items():
                    if key not in target:
                        assert any(all(spans(direction+(0,), space) for direction in basis)
                                   for space in target), pattern
            equivalent += 1
    print(f'{exact} templates have identical spaces and {equivalent} have the same union.')


if __name__ == '__main__':
    main()
