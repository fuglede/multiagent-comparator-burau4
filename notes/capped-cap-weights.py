"""Verify the cap-dependent push frames and their leading Lie maps."""
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path

from sympy import Matrix

notes = Path(__file__).resolve().parent
artin = run_path(str(notes / 'arc-cap-change.py'))
add, neg, mul, one = (artin[name] for name in ('add', 'neg', 'mul', 'one'))
fox_columns = artin['fox_columns']
inverse = artin['transport']['inverse']


def monodromy(exponent):
    return {exponent: 1}


def monodromy_difference(exponent):
    return add(monodromy(exponent), {0: -1})


def multiply_polynomials(factors):
    value = one
    for factor in factors:
        value = mul(value, factor)
    return value


def chain(word, weights):
    coordinates = [{} for _ in weights]
    degree = 0
    for letter in word:
        index = abs(letter)-1
        if letter > 0:
            coordinates[index] = add(coordinates[index], {degree: 1})
            degree += weights[index]
        else:
            degree -= weights[index]
            coordinates[index] = add(coordinates[index], {degree: -1})
    return tuple(coordinates)


def cap_weights(cap):
    """The original cap is label zero; the four disk marks follow it."""
    return tuple(-4 if i == cap else 1 for i in range(5))


def verify_frame(weights):
    cap_weight = -sum(weights)
    boundary = chain((-4, -3, -2, -1), weights)
    spokes = []
    for i in range(3):
        suffix = tuple(range(i+2,5))
        meridian = chain(inverse(suffix)+(i+1,)+suffix, weights)
        multiplier = multiply_polynomials(monodromy_difference(w) for j,w in enumerate(weights[:3])
                                          if j != i)
        # Clear the common product of all endpoint denominators.
        spokes.append(tuple(mul(multiplier, add(mul(monodromy_difference(cap_weight), a),
                                                neg(mul(monodromy_difference(weights[i]), b))))
                            for a,b in zip(meridian, boundary)))
    for i in range(3):
        bridge = tuple(range(3,i,-1))
        twist = inverse(bridge)+(1,2)*3+bridge
        columns = fox_columns(twist, weights)
        scale = monodromy(cap_weight+weights[i])
        for j in range(3):
            if j == i:
                entry = scale
            elif j < i:
                entry = mul(monodromy(cap_weight), monodromy_difference(weights[i]))
            else:
                entry = monodromy_difference(weights[i])
            for k in range(4):
                actual = mul(scale, add(*(mul(s, column[k]) for s,column in zip(spokes[j], columns))))
                expected = mul(entry, spokes[i][k])
                if j != i:
                    expected = add(spokes[j][k], expected)
                assert actual == expected, (weights, i, j, k)


@cache
def slopes(cap):
    weights = cap_weights(cap)
    result = []
    for i in range(3):
        matrix = Matrix.zeros(3)
        for j in range(3):
            matrix[i,j] = weights[i+1] + weights[0]*(i == j)
        result.append(matrix)
    return tuple(result)


@cache
def lyndon_words(rank, degree):
    return tuple(word for word in product(range(rank), repeat=degree)
                 if all(word < word[i:]+word[:i] for i in range(1, degree)))


@cache
def split(word):
    for i in range(1,len(word)):
        if word[i:] in lyndon_words(3,len(word)-i):
            return word[:i], word[i:]
    raise ValueError(word)


def free_product(a, b):
    result = {}
    for left, x in a.items():
        for right, y in b.items():
            word = left+right
            result[word] = result.get(word, 0) + x*y
    return result


@cache
def deletion_value(word):
    if len(word) == 1:
        color, = word
        return {word: 1} if color < 2 else {(0,): -1, (1,): -1}
    left, right = map(deletion_value, split(word))
    result = free_product(left,right)
    for key, value in free_product(right,left).items():
        result[key] = result.get(key, 0) - value
    return {key: value for key,value in result.items() if value}


@cache
def lie_matrix(word, cap):
    if len(word) == 1:
        return slopes(cap)[word[0]]
    left, right = (lie_matrix(piece, cap) for piece in split(word))
    return left*right-right*left


def ranks(degree):
    words = [word for word in lyndon_words(3,degree) if len(set(word)) == 3]
    keys = tuple(product(range(2), repeat=degree))
    deletion = Matrix([tuple(deletion_value(w).get(key, 0) for key in keys) for w in words]).T
    caps = [Matrix([list(lie_matrix(word,cap)) for word in words]).T for cap in range(5)]
    original = Matrix.vstack(deletion,caps[0])
    joint = Matrix.vstack(deletion,*caps)
    if degree == 4:
        _, indices = joint.T.rref()
        assert joint[list(indices),:].det() == -32000
    return len(words), deletion.rank(), original.rank(), joint.rank()


def verify():
    for cap in range(5):
        verify_frame(cap_weights(cap)[1:])
    verify_frame((2,-3,4,1))
    print('Checked six weighted Laurent frames.')
    for degree, expected in ((3,(2,2,2,2)), (4,(9,3,6,9)), (5,(30,6,11,26)),
                             (6,(89,9,12,24)), (7,(258,18,23,43))):
        result = ranks(degree)
        assert result == expected
        print(degree, 'basis, deletion, original, joint', result, flush=True)


if __name__ == '__main__':
    verify()
