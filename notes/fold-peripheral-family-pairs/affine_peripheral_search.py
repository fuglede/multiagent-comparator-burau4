"""Exact affine-lattice support solver and free candidate comparison."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).with_name("peripheral_data.py")))
BUR, MUL, DOT, SUBSTITUTE, FOLD, REDUCE, INVERSE, PERIPHERAL = (
    previous[name] for name in ("BUR", "MUL", "DOT", "SUBSTITUTE", "FOLD", "REDUCE",
                                "INVERSE", "PERIPHERAL")
)
P, Q, D = (previous[name] for name in ("P", "Q", "D"))
ROW, DISK_CANDIDATE, POWER = (previous[name] for name in ("row", "disk_candidate", "power"))
SINGLE = previous["single_entry"]


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def combine(coefficients, vectors, ambient):
    return tuple(sum(c * x for c, x in zip(coefficients, components))
                 for components in zip(*vectors)) if vectors else (0,) * ambient


def add(left, right):
    return tuple(x + y for x, y in zip(left, right))


def unit(size, index):
    return tuple(int(i == index) for i in range(size))


def bezout(a, b):
    x, y = abs(a), abs(b)
    u, up = 1, 0
    v, vp = 0, 1
    while y:
        q, remainder = divmod(x, y)
        x, y = y, remainder
        u, up = up, u - q * up
        v, vp = vp, v - q * vp
    return x, (u if a >= 0 else -u), (v if b >= 0 else -v)


def integer_hyperplane(normal, rhs):
    """Parametrize all integer solutions of a nonzero equation using unimodular columns."""
    size = len(normal)
    values = list(normal)
    columns = [unit(size, i) for i in range(size)]
    for i in range(1, size):
        a, b = values[0], values[i]
        if b == 0:
            continue
        g, u, v = bezout(a, b)
        first, other = columns[0], columns[i]
        columns[0] = combine((u, v), (first, other), size)
        columns[i] = combine((-b // g, a // g), (first, other), size)
        values[0] = g
    pivot = values[0]
    if rhs % pivot:
        return None
    return tuple(rhs // pivot * x for x in columns[0]), columns[1:]


def primitive_equation(normal, rhs):
    g = gcd(*normal)
    if g == 0 or rhs % g:
        return None
    if next(coefficient for coefficient in normal if coefficient) < 0:
        g = -g
    return tuple(coefficient // g for coefficient in normal), rhs // g


def equations(terms):
    """Every nonzero term must collide with another along a degree equality."""
    initial_slope = next(iter(terms))[0]
    period = gcd(*(x - y for slope, _ in terms for x, y in zip(slope, initial_slope)))
    if not period:
        return set()
    by_residue = defaultdict(list)
    by_slope = Counter()
    residue_totals = {}
    signs = Counter()
    for slope, degree in terms:
        residue = degree % period
        by_residue[residue].append((slope, degree))
        by_slope[slope, residue] += 1
        coefficient = terms[slope, degree]
        residue_totals[residue] = add(residue_totals.get(residue, (0,) * len(coefficient)), coefficient)
        for i, value in enumerate(coefficient):
            if value:
                signs[residue, i, value > 0] += 1
    if any(any(total) for total in residue_totals.values()):
        return set()
    anchors = sorted(terms, key=lambda term: len(by_residue[term[1] % period])
                     - by_slope[term[0], term[1] % period])
    best = None
    for anchor, degree in anchors[:8]:
        residue = degree % period
        coefficient = terms[anchor, degree]
        component = min((i for i, value in enumerate(coefficient) if value),
                        key=lambda i: signs[residue, i, coefficient[i] < 0])
        candidates = set()
        for slope, other in by_residue[residue]:
            if slope != anchor and coefficient[component] * terms[slope, other][component] < 0:
                relation = primitive_equation(tuple(x - y for x, y in zip(slope, anchor)), degree - other)
                if relation is not None:
                    candidates.add(relation)
        if not candidates:
            return candidates
        if best is None or len(candidates) < len(best):
            best = candidates
    return best


def restrict(terms, base, basis):
    result = {}
    for (slope, degree), coefficient in terms.items():
        new_term = tuple(dot(slope, v) for v in basis), degree + dot(slope, base)
        combined = add(result.get(new_term, (0,) * len(coefficient)), coefficient)
        if any(combined):
            result[new_term] = combined
        else:
            result.pop(new_term, None)
    return result


def families(terms, origin, basis, seen):
    if not terms:
        yield origin, basis
        return
    for normal, rhs in equations(terms):
        local_origin, local_basis = integer_hyperplane(normal, rhs)
        next_origin = add(origin, combine(local_origin, basis, len(origin)))
        next_basis = tuple(combine(direction, basis, len(origin)) for direction in local_basis)
        key = rref([direction + (0,) for direction in next_basis] + [next_origin + (1,)])
        if key in seen:
            continue
        seen.add(key)
        next_terms = restrict(terms, local_origin, local_basis)
        yield from families(next_terms, next_origin, next_basis, seen)


def rref(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        value = rows[rank][column]
        rows[rank] = [entry / value for entry in rows[rank]]
        for i, row in enumerate(rows):
            if i != rank and row[column]:
                scale = row[column]
                rows[i] = [entry - scale * r for entry, r in zip(row, rows[rank])]
        rank += 1
    return tuple(tuple(row) for row in rows[:rank])


def lies_in_span(row, echelon):
    row = list(row)
    for vector in echelon:
        pivot = next(i for i, x in enumerate(vector) if x)
        scale = row[pivot]
        if scale:
            row = [x - scale * y for x, y in zip(row, vector)]
    return not any(row)


def specialized_constraints(terms, size):
    """Use every unit specialization that stays fixed under the degree slopes."""
    if not terms:
        return []
    width = len(next(iter(terms.values())))
    equations = []
    at_both_units = all(all(component % 2 == 0 for component in slope) for slope, _ in terms)
    for at_negative in ((False, True) if at_both_units else (False,)):
        totals = [0] * width
        constants = [0] * width
        coefficients = [[0] * size for _ in range(width)]
        for (slope, degree), pair in terms.items():
            value_sign = -1 if at_negative and degree % 2 else 1
            derivative_sign = -value_sign if at_negative else value_sign
            for index, coefficient in enumerate(pair):
                totals[index] += coefficient * value_sign
                weight = coefficient * derivative_sign
                constants[index] += weight * degree
                for column, entry in enumerate(slope):
                    coefficients[index][column] += weight * entry
        if any(totals):
            return None
        equations.extend((tuple(row), -constant) for row, constant in zip(coefficients, constants))
    return equations


def solve(terms, size):
    origin = (0,) * size
    basis = tuple(unit(size, i) for i in range(size))
    constraints = specialized_constraints(terms, size)
    if constraints is None:
        return []
    for normal, rhs in constraints:
        local_normal = tuple(dot(normal, v) for v in basis)
        local_rhs = rhs - dot(normal, origin)
        if not any(local_normal):
            if local_rhs:
                return []
            continue
        solution = integer_hyperplane(local_normal, local_rhs)
        if solution is None:
            return []
        start, directions = solution
        terms = restrict(terms, start, directions)
        origin = add(origin, combine(start, basis, size))
        basis = tuple(combine(v, basis, size) for v in directions)
    distinct = {}
    for base, directions in families(terms, origin, basis, set()):
        key = rref([direction + (0,) for direction in directions] + [base + (1,)])
        distinct.setdefault(key, (base, directions))
    maximal = []
    for key, value in sorted(distinct.items(), key=lambda item: -len(item[0])):
        if any(all(lies_in_span(row, other) for row in key) for other, _ in maximal):
            continue
        maximal.append((key, value))
    return maximal


def evaluation(terms, parameters):
    return restrict(terms, parameters, ())


def points_on_family(origin, basis, slopes):
    if not basis:
        return [origin]
    restricted_slopes = {tuple(dot(slope, direction) for direction in basis) for slope in slopes}
    direction_seed = 1
    while True:
        direction = tuple(direction_seed**i for i in range(len(basis)))
        if len({dot(direction, slope) for slope in restricted_slopes}) == len(restricted_slopes):
            break
        direction_seed += 1
    delta = combine(direction, basis, len(origin))
    return [add(origin, tuple(i * x for x in delta)) for i in range(len(restricted_slopes))]


def expanded_word(tiles, exponents):
    word = tiles[0]
    for exponent, tile in zip(exponents, tiles[1:]):
        word += POWER(PERIPHERAL, exponent) + tile
    return REDUCE(word)


def witness(tiles, parameters, single):
    word = expanded_word(tiles, parameters)
    candidate = SINGLE["candidate_word"](word) if single else DISK_CANDIDATE(word)
    if not candidate:
        return False
    assert not any(ROW(word)[:1 if single else 2])
    if single:
        artin = SINGLE["check_candidate"](word, candidate)
    else:
        artin = REDUCE(previous["COMMUTATOR"](previous["SUBDISK"], SUBSTITUTE(word, FOLD)))
        assert BUR(artin) == BUR(SUBSTITUTE(candidate, FOLD)) == previous["ID"]
    print("WITNESS", tiles, parameters, word, candidate, artin, flush=True)
    return True
