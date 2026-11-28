"""Validate and combine the four disjoint radius-five replay logs."""

from ast import literal_eval
from collections import Counter
from pathlib import Path


def main():
    combined = Counter()
    for shard in range(4):
        path = Path(f'fast5-{shard}.txt')
        records = path.read_text().splitlines()
        if len(records) < 2 or not records[-2].startswith('Radius 5:'):
            raise SystemExit(f'{path} is missing the final radius-five count record.')
        counts = Counter(literal_eval(records[-1]))
        assert counts['canonical residue pairs'] == counts['unique templates']
        assert counts['jet locus shear-fixed'] + counts['no integer jets'] + counts['exact search templates'] == counts['unique templates']
        assert counts['exact nonempty'] + counts['exact empty'] == counts['exact search templates']
        combined.update(counts)
    assert combined['signed-b pairs'] == 1_250_726_096
    assert combined['unique templates'] == 2_970_664
    print(dict(combined))


if __name__ == '__main__':
    main()
