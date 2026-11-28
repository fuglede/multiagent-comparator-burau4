"""Check that the native canonical and unrestricted radius-four pairs cover the same templates."""

import argparse
from pathlib import Path

from single_family_lift import native_pass, prepare
from single_family_pairs import relative_tiles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', default='./lift-incidence')
    options = parser.parse_args()
    radius = 4
    _, _, buckets = prepare(radius)
    binary = str(Path(options.binary).resolve())
    unrestricted, canonical = set(), set()
    for _, rows, columns in buckets:
        for i, j in native_pass(rows, columns, binary):
            unrestricted.add(relative_tiles(rows[i][0], columns[j][0]))
        for i, j in native_pass(rows, columns, binary, radius):
            template = relative_tiles(rows[i][0], columns[j][0])
            assert template not in canonical
            canonical.add(template)
    assert unrestricted == canonical
    print(f'All {len(canonical):,} radius-four templates match, each with its unique canonical split.')


if __name__ == '__main__':
    main()
