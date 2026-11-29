"""Replay the Laurent identities for a joining arc with one crossing."""

from itertools import product
from pathlib import Path
from runpy import run_path

cross = run_path(str(Path(__file__).with_name("arc-cross-face.py")))
add, neg, mul, conjugate = (cross[key] for key in ("add", "neg", "mul", "conjugate"))
burau, multiply, power = (cross[key] for key in ("burau", "multiply", "power"))
zero, one, t, u = (cross[key] for key in ("zero", "one", "t", "u"))
form, last_three = (cross[key] for key in ("form", "last_three"))


def norm(poly):
    return mul(poly, conjugate(poly))


def evaluate(poly, point):
    return sum(coefficient * pow(point, degree, 7)
               for degree, coefficient in poly.items()) % 7


def main():
    k = {0: 1, 3: 1, 4: -1}
    z = {0: 1, 1: -1, 3: 1}
    q = {3: -1, 4: 1}
    axis = (z, mul(add(one, u), q), q)
    reference_word = (-1,) + last_three
    reference = burau(reference_word)
    reference_twist = burau(reference_word + (1,) + cross["inverse"](reference_word))
    middle_twist = cross["y"]
    assert multiply(multiply(reference_twist, middle_twist), reference_twist) != multiply(
        multiply(middle_twist, reference_twist), middle_twist)
    assert tuple(mul(neg(t), row[0]) for row in reference) == axis
    assert add(k, mul(cross["factor"], q)) == z
    assert cross["gram"](axis) == neg(add(one, t))
    assert k == add(axis[0], neg(mul(add(one, u), axis[1])), mul(u, axis[2]))
    s = add(t, u)
    assert add(norm(k), mul(s, norm(z))) == add(one, s)
    assert norm(z) == {-3: 1, -2: -1, -1: -1, 0: 3, 1: -1, 2: -1, 3: 1}

    shapes = []
    for degree, (middle, last) in product((1, 2), product((-1, 1), repeat=2)):
        candidate = {0: 1, degree: middle, 3: last}
        if norm(candidate) == norm(z):
            shapes.append(candidate)
    assert shapes == [z, {0: 1, 2: -1, 3: 1}]
    residues = []
    for shape, sign, residue in product(shapes, (-1, 1), range(3)):
        if all(sign * pow(point, residue, 7) * evaluate(shape, point) % 7 == evaluate(k, point)
               for point in (2, 4)):
            residues.append((shape, sign, residue))
    assert residues == [(z, 1, 0)]

    plane = ((zero, axis[0]), (one, axis[1]), (zero, axis[2]))
    dual = multiply(tuple(tuple(conjugate(entry) for entry in column) for column in zip(*plane)),
                    form)
    gram = multiply(dual, plane)
    (a, b), (c, d) = gram
    determinant = add(mul(a, d), neg(mul(b, c)))
    expected = {5: 1, 4: -1, 2: 2, 1: -1, 0: 2, -2: -1, -3: 1}
    assert determinant == expected
    adjugate = ((d, neg(b)), (neg(c), a))
    numerator = multiply(multiply(plane, adjugate), dual)
    expected_10 = mul(mul(t, add(t, neg(one))),
                      mul(add(t, one), add({2: 1}, neg(t), one)))
    assert numerator[1][0] == expected_10

    for exponent in range(-16, 17):
        transported = multiply(burau(power(last_three, -exponent)),
                               tuple((entry,) for entry in axis))
        normalized = tuple(mul({3 * exponent: 1}, row[0]) for row in transported)
        assert normalized[0] == mul({3 * exponent: 1}, z)
        assert normalized[1] == mul(add(one, u), normalized[2])
        assert add(k, mul(cross["factor"], normalized[2])) == normalized[0]
    print("Checked the norm, both coefficient shapes, the residue obstruction,")
    print("the projector denominator, and 33 signed twist powers.")


def census():
    faces = cross["faces"]
    source = faces["SOURCE"]
    balanced = distinct = joined = 0
    for n in range(2, 21, 2):
        for weights in set(source["representative_weights"](n)):
            if not source["eligible"](weights, n):
                continue
            terms = faces["crossings"](weights, n)
            if terms is None:
                continue
            if sum(sign * (-1 if degree % 2 else 1) for _, _, degree, sign in terms):
                continue
            balanced += 1
            leaves, outer, adjacency = faces["face_data"](terms)
            if len(set(leaves + (outer,))) != 5:
                continue
            distinct += 1
            if any((left, right) in adjacency for left in leaves[:2] for right in leaves[2:]):
                joined += 1
    assert (balanced, distinct, joined) == (782, 93, 45)
    print(f"Checked {balanced} balanced tracks. Of the {distinct} with five distinct faces, "
          f"{joined} have adjacent faces from different arcs.")


if __name__ == "__main__":
    main()
    census()
