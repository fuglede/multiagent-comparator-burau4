"""Exact Laurent and Hurwitz-action checks for three published modular witnesses."""

X = (1, 2, 3)
Y = X + (1,)
DELTA = (1, 2, 1, 3, 2, 1)

# Cooper–Long (1998), p. 132. Uppercase denotes an inverse.
MOD_THREE_XY = """
X Y X y x Y x y x Y x Y X y x y X Y X Y
X y x Y X Y X y x Y x y x Y x Y
X y x y x Y X Y x y x Y X Y X y x Y
x y x Y x Y X y x y x Y X Y x y x Y
""".split()

# Gibson–Williamson–Yacobi (arXiv:2310.02403v1), §5, positive Artin part.
MOD_FIVE_POSITIVE = tuple(map(int, """
1 3 1 3 1 3 2 2 1 3 3 2 2 1 3 3 2 2 2 1 3 1 3 2 1 2 1 3 1 3 2 1 2 1 3 1 3 2 2 2 1 3 3
2 2 1 3 3 2 2 1 3 1 3 1 2 3 2 1 1 3 2 1 2 1 3 1 3 2 1 2 1 3 1 3 2 2 1 3 2 2 1 3 2 2 2 1
3 3 2 2 1 3 3 2 2 1 3 1 2 3 2 1 1 3 2 1 2 1 3 1 3 2 1 2 1 3 1 2 3 2 1 1 3 2 2 1 3 3 2
2 1 3 3 2 2 2 1 3 2 2 1 3 1 2 3 2 2 1 3 1 2 3 2 2 1 3 1 2 3 2 1
""".split()))


def inverse(word):
    return tuple(-letter for letter in reversed(word))


def reduce_word(word):
    reduced = []
    for letter in word:
        if reduced and reduced[-1] == -letter:
            reduced.pop()
        else:
            reduced.append(letter)
    return tuple(reduced)


def commutator(a, b):
    return a + b + inverse(a) + inverse(b)


def words():
    mod_two = commutator(X, Y + X + Y) * 4
    xy_letters = {'x': X, 'y': Y, 'X': inverse(X), 'Y': inverse(Y)}
    mod_three = tuple(letter for name in MOD_THREE_XY for letter in xy_letters[name])
    mod_five = inverse(DELTA) * 27 + MOD_FIVE_POSITIVE
    return {2: reduce_word(mod_two), 3: reduce_word(mod_three), 5: reduce_word(mod_five)}


ZERO, ONE, T, T_INV = {}, {0: 1}, {1: 1}, {-1: 1}
NEG_T, NEG_T_INV = {1: -1}, {-1: -1}
GENERATORS = {
    1: ((NEG_T, ONE, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)),
    2: ((ONE, ZERO, ZERO), (T, NEG_T, ONE), (ZERO, ZERO, ONE)),
    3: ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, T, NEG_T)),
   -1: ((NEG_T_INV, T_INV, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)),
   -2: ((ONE, ZERO, ZERO), (ONE, NEG_T_INV, T_INV), (ZERO, ZERO, ONE)),
   -3: ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ONE, NEG_T_INV)),
}
IDENTITY = tuple(tuple(ONE if i == j else ZERO for j in range(3)) for i in range(3))


def dot(row, column):
    result = {}
    for left, right in zip(row, column):
        for i, a in left.items():
            for j, b in right.items():
                result[i + j] = result.get(i + j, 0) + a * b
    return {power: coefficient for power, coefficient in result.items() if coefficient}


def multiply(left, right):
    return tuple(tuple(dot(row, column) for column in zip(*right)) for row in left)


def burau(word):
    matrix = IDENTITY
    for letter in word:
        matrix = multiply(matrix, GENERATORS[letter])
    return matrix


def integral_difference(matrix):
    for i, row in enumerate(matrix):
        for j, polynomial in enumerate(row):
            powers = polynomial.keys() | {0}
            for power in sorted(powers):
                coefficient = polynomial.get(power, 0)
                expected = int(i == j and power == 0)
                if coefficient != expected:
                    yield i + 1, j + 1, power, coefficient, expected


def compose(left, right):
    return tuple(left[i] for i in right)


def invert_permutation(permutation):
    return tuple(permutation.index(i) for i in range(len(permutation)))


def hurwitz(word, colors):
    colors = list(colors)
    for letter in reversed(word):
        i = abs(letter) - 1
        a, b = colors[i:i+2]
        if letter > 0:
            colors[i:i+2] = compose(compose(a, b), invert_permutation(a)), a
        else:
            colors[i:i+2] = b, compose(compose(invert_permutation(b), a), b)
    return tuple(colors)


# Permutations of 0, 1, 2, stored by their images of those three points.
E, S01, S12, S02 = (0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 1, 0)
HURWITZ_CERTIFICATES = {
    2: ((E, E, S12, S01), (E, E, S02, S12)),
    3: ((E, S12, S12, S01), (E, S02, S01, S12)),
    5: ((E, S12, S12, S01), (E, S02, S02, S01)),
}
INTEGRAL_CERTIFICATES = {2: (-4, 8), 3: (-13, 18), 5: (-26, 625)}


def main():
    assert len(MOD_FIVE_POSITIVE) == 162
    assert len(MOD_THREE_XY) == 72
    for generator in (1, 2, 3):
        assert multiply(GENERATORS[generator], GENERATORS[-generator]) == IDENTITY
        assert multiply(GENERATORS[-generator], GENERATORS[generator]) == IDENTITY
    for prime, word in words().items():
        assert sum(1 if letter > 0 else -1 for letter in word) == 0
        matrix = burau(word)
        assert all((coefficient - expected) % prime == 0
                   for _, _, _, coefficient, expected in integral_difference(matrix))
        power, coefficient = INTEGRAL_CERTIFICATES[prime]
        assert power < 0 and coefficient != 0 and matrix[0][0][power] == coefficient
        before, after = HURWITZ_CERTIFICATES[prime]
        assert before != after and hurwitz(word, before) == after
        print(f'p={prime}: {len(word)} signed letters, modular identity, '
              f'integral (1,1) coefficient at t^{power} = {coefficient}')
        print(f'  Hurwitz action on S3: {before} -> {after}')


if __name__ == '__main__':
    main()
