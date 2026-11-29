"""Check the original Artin matrices and count shared endpoint faces."""

from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path

notes = Path(__file__).resolve().parent
artin = run_path(str(notes / "modular-witnesses.py"))
faces = run_path(str(notes / "arc-stabilizer-faces.py"))
burau, multiply, inverse = (artin[key] for key in ("burau", "multiply", "inverse"))
zero, one, t, u = (artin[key] for key in ("ZERO", "ONE", "T", "T_INV"))
x, y, z = (artin["GENERATORS"][letter] for letter in (1, 2, 3))


def add(*terms):
    result = Counter()
    for term in terms:
        result.update(term)
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def neg(poly):
    return {degree: -coefficient for degree, coefficient in poly.items()}


def conjugate(poly):
    return {-degree: coefficient for degree, coefficient in poly.items()}


def mul(left, right):
    return artin["dot"]((left,), (right,))


def power(word, exponent):
    return (word if exponent >= 0 else inverse(word)) * abs(exponent)


factor = add(one, u, {-2: 1})
upper = add(one, t, {2: 1})
last_three = (3, 2) * 3
first_three = (2, 1) * 3
form = ((neg(add(one, t)), one, zero),
        (t, neg(add(one, t)), one),
        (zero, t, neg(add(one, t))))


def gram(column):
    dual = (tuple(map(conjugate, column)),)
    return multiply(multiply(dual, form), tuple((item,) for item in column))[0][0]


def check_word(word):
    matrix = burau(word)
    assert multiply(matrix, y) == multiply(y, matrix)
    first = tuple(row[0] for row in matrix)
    assert tuple(sum(item.values()) for item in first) == (1, 0, 0)
    assert gram(first) == neg(add(one, t))
    if mul(t, first[1]) != mul(add(one, t), first[2]):
        return False
    lam = matrix[1][1]
    assert mul(lam, conjugate(lam)) == one
    q = mul(first[2], conjugate(lam))
    normalized = tuple(mul(item, conjugate(lam)) for item in first)
    assert normalized == (add(one, mul(factor, q)), mul(add(one, u), q), q)
    assert add(q, mul({2: 1}, conjugate(q)), mul(upper, mul(q, conjugate(q)))) == zero
    assert len(normalized[0]) == 1
    ((degree, sign),) = normalized[0].items()
    assert sign == 1 and degree % 3 == 0
    adjusted = multiply(burau(power(last_three, degree // 3)), matrix)
    assert adjusted[1][0] == adjusted[2][0] == zero
    assert multiply(adjusted, x) == multiply(x, adjusted)
    assert multiply(adjusted, burau(first_three)) == multiply(burau(first_three), adjusted)
    return True


def calibration():
    positive = 0
    for exponent in range(-8, 9):
        for inner in (-1, 0, 1):
            word = power(last_three, exponent) + power(first_three, inner)
            assert check_word(word)
            positive += 1
    random = Random(20261128)
    first_to_middle = (1, 2)
    cable = (2, 1, 1, 2)
    generators = ((1, 1), (3, 3), cable)
    directions = (*generators, *(inverse(g) for g in generators))
    random_zeros = 0
    for _ in range(256):
        middle = tuple(letter for _ in range(random.randrange(1, 13))
                       for letter in random.choice(directions))
        word = first_to_middle + middle + inverse(first_to_middle)
        random_zeros += check_word(word)
    print("Calibrated", positive, "prescribed zeros and 256 cabled words.")
    print("The cabled sample contained", random_zeros, "additional exact zeros.")


def census():
    source = faces["SOURCE"]
    counts = Counter()
    for n in range(2, 21, 2):
        for weights in set(source["representative_weights"](n)):
            if not source["eligible"](weights, n):
                continue
            terms = faces["crossings"](weights, n)
            if terms is None:
                continue
            if sum(sign * (-1 if level % 2 else 1) for _, _, level, sign in terms):
                continue
            endpoint_faces = faces["face_count"](terms)
            counts["balanced"] += 1
            counts["same pair shares a face"] += (
                endpoint_faces[0] == endpoint_faces[1] or endpoint_faces[2] == endpoint_faces[3])
            counts["cross pair shares a face"] += bool(
                set(endpoint_faces[:2]).intersection(endpoint_faces[2:]))
            counts["all four distinct"] += len(set(endpoint_faces)) == 4
    assert counts["balanced"] == 782 and counts["all four distinct"] == 432
    print(dict(counts))


if __name__ == "__main__":
    calibration()
    census()
