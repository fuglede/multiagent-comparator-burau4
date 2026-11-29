"""Replay affine wrap substitutions using the integral folding action."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache, reduce
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path
from subprocess import check_output

notes = Path(__file__).resolve().parent
arithmetic = run_path(str(notes / 'modular-witnesses.py'))
artin = run_path(str(notes / 'arc-pair-search.py'))
inverse, commutator, multiply, burau, identity, free_reduce = (
    arithmetic[name] for name in ('inverse', 'commutator', 'multiply', 'burau',
                                  'IDENTITY', 'reduce_word')
)
first = (3, 3, 4, 3, 2, 1, -3, 4, 3, 2, -1, -1, 4)
second = (1, 1, -2, 4, 1, -3, 2, -4, 3, 1, 4, 1, -2, -4, -4, 3)
witness = commutator(first + (3,) + inverse(first), second + (2,) + inverse(second))
numbers = {'a': 1, 'A': -1, 'b': 2, 'B': -2}
alphabets = {v: k for k, v in numbers.items()}
fields = ((2147483647, 2147483645), (998244353, 37))
actions = {
    1: {1: (1,), 2: (-1, 2)},
    -1: {1: (1,), 2: (1, 2)},
    2: {1: (2,), 2: (2, -1, 2)},
    -2: {1: (1, -2, 1), 2: (1,)},
}
for images in actions.values():
    images.update({-c: inverse(w) for c, w in tuple(images.items())})
fold = {1: (3, -1), 2: (2, 3, -1, -2)}
fold.update({-c: inverse(w) for c, w in tuple(fold.items())})


def evaluate_affine(word, wrap_degree=0, wrap_sign=1):
    identity4 = tuple(tuple({0: 1} if i == j else {} for j in range(4)) for i in range(4))
    generators = {}
    for i, exponent in product(range(4), (1, -1)):
        matrix = list(map(list, identity4))
        matrix[i][i] = {2 * exponent: -1}
        for j in ((i + 1) % 4, (i - 1) % 4):
            shift = wrap_degree if (i, j) == (0, 3) else -wrap_degree if (i, j) == (3, 0) else 0
            sign = wrap_sign if {i, j} == {0, 3} else 1
            matrix[i][j] = {exponent + shift: -sign}
        generators[exponent * (i + 1)] = tuple(map(tuple, matrix))
    assert all(multiply(generators[i], generators[-i]) == identity4 for i in range(1, 5))
    return reduce(multiply, (generators[i] for i in word), identity4), identity4


def rotate(letter, rotation):
    return (1 if letter > 0 else -1) * (1 + (abs(letter) - 1 + rotation) % 4)


def expand_folding(word):
    return tuple(i for letter in word for i in fold[letter])


def project(word, wrap, rotation):
    generators = {1: (1,), 2: (2,), 3: (3,), 4: wrap}
    generators.update({-letter: inverse(w) for letter, w in tuple(generators.items())})
    return free_reduce(i for letter in word for i in generators[rotate(letter, rotation)])


@cache
def base_action(word):
    if not word:
        return {c: (c,) for c in (-2, -1, 1, 2)}
    tail = actions[word[-1]]
    prefix = base_action(word[:-1])
    return {c: free_reduce(x for y in w for x in prefix[y]) for c, w in tail.items()}


def folded_candidate(word, rotation):
    reduced, base = [], ()

    def append(letters):
        images = base_action(base)
        for letter in letters:
            for symbol in images[letter]:
                if reduced and reduced[-1] == -symbol:
                    reduced.pop()
                else:
                    reduced.append(symbol)

    for original in witness:
        letter = rotate(original, rotation)
        sign = 1 if letter > 0 else -1
        if abs(letter) == 4:
            append(word)
            base = free_reduce(base + (2 * sign,))
            append(inverse(word))
        elif abs(letter) == 3:
            append((sign,))
            base = free_reduce(base + (sign,))
        else:
            base = free_reduce(base + (letter,))
    return tuple(reduced), base


def field_test(word, rotation, prime, parameter):
    def evaluate(poly):
        return sum(c * pow(parameter, d, prime) for d, c in poly.items()) % prime

    conjugator = expand_folding(word)
    wrap = conjugator + (2,) + inverse(conjugator)
    projector = lambda i: tuple(tuple(evaluate(p) - int(r == c) for c, p in enumerate(row))
                                for r, row in enumerate(burau(wrap if i == 4 else (i,))))
    left, right = rotate(3, rotation), rotate(2, rotation)
    left_axis = tuple(evaluate(row[1]) for row in burau(conjugator)) if left == 4 else tuple(
        int(i + 1 == left) for i in range(3))
    right_axis = tuple(evaluate(row[1]) for row in burau(conjugator)) if right == 4 else tuple(
        int(i + 1 == right) for i in range(3))
    matrix = burau(project(inverse(first) + second, wrap, rotation))
    carried = tuple(sum(evaluate(e) * v for e, v in zip(row, right_axis)) % prime for row in matrix)
    left_row = next(row for row in projector(left) if any(c % prime for c in row))
    if sum(u * v for u, v in zip(left_row, carried)) % prime == 0:
        return 'O'
    if all((carried[i]*left_axis[j] - carried[j]*left_axis[i]) % prime == 0
           for i, j in ((0, 1), (0, 2), (1, 2))):
        return 'P'
    return None


def parse(text):
    for line in text.splitlines():
        label, rotation, kind, word = line.split()
        assert label == 'candidate' and kind in ('O', 'P')
        parsed = tuple(numbers[c] for c in word) if word != '.' else ()
        yield int(rotation), kind, parsed


def calibrate(executable):
    affine, identity4 = evaluate_affine(witness)
    assert affine == identity4
    retained_wraps = []
    for degree, sign in product(range(-18, 19), (1, -1)):
        if evaluate_affine(witness, degree, sign)[0] == identity4:
            retained_wraps.append((degree, sign))
    assert retained_wraps == [(0, 1)]
    for rotation in range(4):
        word, base = folded_candidate((), rotation)
        assert not word
        assert all(artin['artin_image'](base, i, 3) == (i,) for i in range(1, 4))
    for rotation, spelling in product(range(4), ('a', 'b', 'ab', 'aBAb')):
        word = tuple(numbers[c] for c in spelling)
        u = expand_folding(word)
        folded, _ = folded_candidate(word, rotation)
        assert burau(expand_folding(folded)) == burau(project(witness, u + (2,) + inverse(u), rotation))
    assert all(all(p % d for d in range(2, isqrt(p) + 1)) for p, _ in fields)
    words, frontier = [()], [()]
    for _ in range(3):
        frontier = [w + (i,) for w in frontier for i in fold if not w or w[-1] != -i]
        words.extend(frontier)
    expected = set()
    for w, rotation in product(words, range(4)):
        kind, other = (field_test(w, rotation, *field) for field in fields)
        if kind is not None and kind == other:
            expected.add((rotation, kind, w))
    reported = list(parse(check_output([executable, '3'], text=True)))
    assert len(reported) == len(expected) and set(reported) == expected
    print(f'Calibrated affine identity, fixed folds, and {len(words)*4} direct field tests.', flush=True)


def verify(paths):
    counts = Counter()
    for path in paths:
        for rotation, kind, word in parse(path.read_text()):
            counts['field hits'] += 1
            decoded, _ = folded_candidate(word, rotation)
            if not decoded:
                counts['trivial braid'] += 1
            elif burau(expand_folding(decoded)) == identity:
                u = expand_folding(word)
                expanded = project(witness, u + (2,) + inverse(u), rotation)
                assert burau(expanded) == identity
                spelling = ''.join(alphabets[l] for l in decoded)
                Path('WITNESS-affine-fold-conjugation.txt').write_text(spelling + '\n')
                print('WITNESS', spelling, expanded, flush=True)
                return
            else:
                counts['Laurent nonidentity'] += 1
    print('finished', dict(counts), flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path)
    parser.add_argument('candidates', nargs='*', type=Path)
    args = parser.parse_args()
    calibrate(args.executable.resolve())
    verify(args.candidates)


if __name__ == '__main__':
    main()
