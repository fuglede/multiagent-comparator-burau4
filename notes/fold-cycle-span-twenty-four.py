"""Replay the alternating plane span and the opposite-pair order constraint."""

from itertools import product
from runpy import run_path

arith = run_path("notes/free-group-ping-pong.py")
mat, mul, product_matrices = (arith[name] for name in ("mat", "mul", "product"))
s, p = {-1: 1, 1: 1}, {-1: 1, 0: -1, 1: 1}
q, qb = {0: 1, 1: -1}, {0: 1, -1: -1}
edge = mat((p, mul(s, qb)), (q, {k: -v for k, v in p.items()}))


def check_degrees():
    checked = 0
    for length in range(6):
        for exponents in product((-2, -1, 1, 2), repeat=length):
            column = mat((p,), (q,))
            for exponent in exponents:
                diagonal = mat(({exponent: (-1)**(exponent % 2)}, 0), (0, 1))
                column = product_matrices(edge, diagonal, column)
            d, transverse = (row[0] for row in column)
            least = -length + sum(min(k, 0) for k in exponents)
            greatest = length + 1 + sum(max(k, 0) for k in exponents)
            assert (min(transverse), max(transverse)) == (least, greatest)
            assert (min(d), max(d)) == (least-1, greatest)
            assert all(abs(f[i]) == 1 for f in (d, transverse) for i in (min(f), max(f)))
            assert greatest-least == 2*length+1+sum(map(abs, exponents))
            checked += 1
    return checked


def check_cycles():
    for signs in product((-1, 1), repeat=6):
        if sum(signs):
            continue
        changes = tuple(signs[i] != signs[(i+1) % 6] for i in range(6))
        if sum(changes) == 2:
            left, right = (i for i, change in enumerate(changes) if change)
            assert right-left == 3
        if sum(changes) == 4:
            assert any((changes+changes)[i:i+6] == (False, True, False, True, True, True)
                       for i in range(6))
    allowed = set()
    for a, b, c, d in product((1, 2), repeat=4):
        orders = (0, a, 0, b, c, d)
        if all(orders[i]+orders[i+1] == orders[i+3]+orders[(i+4) % 6] for i in range(3)):
            allowed.add((a, b, c, d))
    assert allowed == {(2, 1, 1, 1)}
    assert 5**2 < 27 < 6**2


if __name__ == "__main__":
    count = check_degrees()
    check_cycles()
    print(f"Checked {count} alternating plane products and all balanced six-edge sign patterns.")
