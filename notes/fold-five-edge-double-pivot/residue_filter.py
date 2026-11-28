"""Check whether an integer affine lattice can satisfy the fifth-root sieve."""

from collections import defaultdict


def fifth_residues(path, start, stop, shard, shards):
    grouped = defaultdict(lambda: defaultdict(set))
    with path.open() as stream:
        for line in stream:
            shape, *r = map(int, line.split())
            if start <= shape < stop and shape % shards == shard:
                grouped[shape][tuple(x % 2 for x in r)].add(tuple(x % 5 for x in r))
    return grouped


def row_space(basis):
    rows = [list(x % 5 for x in vector) for vector in basis]
    rank = 0
    pivots = []
    for col in range(5):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][col], -1, 5)
        rows[rank] = [(x * inverse) % 5 for x in rows[rank]]
        for i, row in enumerate(rows):
            multiplier = row[col]
            if i != rank and multiplier:
                rows[i] = [(x - multiplier * y) % 5 for x, y in zip(row, rows[rank])]
        pivots.append(col)
        rank += 1
    return tuple(pivots), tuple(tuple(row) for row in rows[:rank])


def quotient_value(point, constraints):
    return tuple((point[i] - sum(point[j] * c for j, c in row)) % 5
                 for i, row in constraints)


class ResidueFilter:
    def __init__(self, allowed):
        self.allowed = allowed
        self.projections = {}
        self.spaces = {}

    def allows(self, residues, origin, basis):
        parity = tuple(r % 2 for r in residues)
        allowed = self.allowed.get(parity)
        if not allowed:
            return False
        # The search uses m = r + 6k, and 6 is 1 modulo 5.
        point = tuple((r + x) % 5 for r, x in zip(residues, origin))
        if not basis:
            return point in allowed
        space = self.spaces.get(basis)
        if space is None:
            space = row_space(basis)
            if len(self.spaces) >= 2048:
                self.spaces.clear()
            self.spaces[basis] = space
        pivots, rows = space
        if len(pivots) == 5:
            return True
        key = parity, space
        info = self.projections.get(key)
        if info is None:
            constraints = tuple((i, tuple((p, row[i]) for p, row in zip(pivots, rows) if row[i]))
                                for i in range(5) if i not in pivots)
            projections = {quotient_value(x, constraints) for x in allowed}
            info = constraints, projections
            if len(self.projections) >= 2048:
                self.projections.clear()
            self.projections[key] = info
        constraints, projections = info
        return quotient_value(point, constraints) in projections
