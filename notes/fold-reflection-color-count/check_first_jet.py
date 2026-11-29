"""Verify the Laurent first jets at t = -1 for three S crossings."""

from pathlib import Path
from runpy import run_path

arithmetic = run_path(str(Path(__file__).resolve().parents[1] / "modular-witnesses.py"))
multiply, dot, identity = (arithmetic[name] for name in ("multiply", "dot", "IDENTITY"))

# Use x = -t so all variable diagonal powers are x^m.
zero, one = {}, {0: 1}
s = {-1: -1, 1: -1}
p = {-1: -1, 0: -1, 1: -1}
q = {0: 1, 1: 1}
qbar = {-1: 1, 0: 1}
swap = ((zero, one, zero), (one, zero, zero), (zero, zero, one))
turn = ((one, zero, zero),
        (zero, p, dot((s,), (qbar,))),
        (zero, q, {degree: -coefficient for degree, coefficient in p.items()}))
form_at_one = (1, 1, -2)


def diagonal_power(exponent):
    return (({-exponent: 1}, zero, zero),
            (zero, {exponent: 1}, zero),
            (zero, zero, one))


def laurent_word(factors):
    result = identity
    for factor in factors:
        result = multiply(result, factor)
    return result


def at_one(matrix):
    return tuple(tuple(sum(entry.values()) for entry in row) for row in matrix)


def first_jet(matrix):
    return tuple(tuple(sum(degree * coefficient for degree, coefficient in entry.items())
                       for entry in row) for row in matrix)


def product(factors):
    result = at_one(identity)
    for factor in factors:
        result = tuple(tuple(sum(a*b for a, b in zip(row, column)) for column in zip(*factor))
                       for row in result)
    return result


def interleave(matrices, extra):
    return [matrix for pair in zip(matrices, [extra]*len(matrices)) for matrix in pair]


def self_adjoint_jet(derivative):
    # Derivative of Laurent conjugation at x = 1 changes sign, and J'(1) = 0.
    return tuple(form_at_one[i]*derivative[i][j] + form_at_one[j]*derivative[j][i]
                 for i in range(3) for j in range(i, 3))


def coefficient_rows(parities):
    local = [at_one(turn if parity else identity) for parity in parities]
    derivatives = (((-1, 0, 0), (0, 1, 0), (0, 0, 0)),
                   ((1, 0, 0), (0, -9, -12), (0, 6, 8)))
    columns = []
    for i in range(len(local)):
        for derivative in derivatives:
            factors = local.copy()
            factors[i] = product((derivative, factors[i]))
            columns.append(self_adjoint_jet(product(interleave(factors, at_one(swap)))))
    return tuple(zip(*columns))


def verify():
    a = diagonal_power(1)
    c = laurent_word((turn, diagonal_power(-1), turn))
    assert multiply(turn, turn) == multiply(swap, swap) == identity
    assert at_one(a) == at_one(c) == at_one(identity)
    assert at_one(turn) == ((1, 0, 0), (0, -3, -4), (0, 2, 3))
    expected = {
        (0, 0, 0): (
            (0, 0, 0, 0, 0, 0), (0, -8, 0, -8, 0, -8), (0, -12, 0, -12, 0, -12),
            (0, 0, 0, 0, 0, 0), (0, -12, 0, -12, 0, -12), (0, -32, 0, -32, 0, -32)),
        (0, 1, 1): (
            (16, -16, -16, 0, 0, 16), (0, -48, 0, 0, 0, 0), (12, -72, -12, 0, 0, 12),
            (0, -48, 0, 0, 0, 0), (-4, -104, 4, 0, 0, -4), (0, -192, 0, 0, 0, 0)),
    }
    for parities, rows in expected.items():
        assert coefficient_rows(parities) == rows
        factors = [turn if parity else identity for parity in parities]
        base = laurent_word(interleave(factors, swap))
        assert multiply(base, base) == identity
        assert self_adjoint_jet(first_jet(base)) == (0,)*6
        # Recompute each coefficient by full Laurent multiplication of the corresponding word.
        direct = []
        for i in range(3):
            for lift in (a, c):
                selected = factors.copy()
                selected[i] = multiply(lift, selected[i])
                direct.append(self_adjoint_jet(first_jet(laurent_word(interleave(selected, swap)))))
        assert tuple(zip(*direct)) == rows
        print("Parities", parities, "verified six first-jet equations")


if __name__ == "__main__":
    verify()
