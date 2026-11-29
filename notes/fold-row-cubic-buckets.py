"""Check the two signed grid sums used to group projective rows."""

from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path

here = Path(__file__).resolve().parent
source = run_path(str(here / "fold-projective-row.py"))
ROTATION = {1: (2,), -1: (-2,), 2: (-2, -1, 2), -2: (-2, 1, 2)}
artin, fold, substitute, inverse, reduce_word = (
    source[key] for key in ("BUR", "FOLD", "SUBSTITUTE", "INVERSE", "REDUCE")
)


def data(word):
    x = y = first = second = 0
    for letter in word:
        if abs(letter) == 1:
            second += letter * (y * (y + 1) // 2)
            x += letter
        else:
            first += (letter // 2) * (x * (x - 1) // 2)
            y += letter // 2
    return x, y, first, second


def check_closed(word):
    x, y, first, second = data(word)
    assert (x, y) == (0, 0)
    row = source["row"](word)
    derivative = sum(degree * coefficient * (-1 if degree % 2 == 0 else 1)
                     for degree, coefficient in row[0].items())
    assert derivative == -6 * second

    rotated = reduce_word(substitute(word, ROTATION))
    assert data(rotated)[3] == -first
    rotated_row = source["row"](rotated)
    rotated_derivative = sum(degree * coefficient * (-1 if degree % 2 == 0 else 1)
                             for degree, coefficient in rotated_row[0].items())
    assert rotated_derivative == 6 * first


def forward_counts(radius):
    totals = Counter()
    frontier = Counter()
    cutoff = min(3, radius)
    for word in source["words"](cutoff):
        if source["canonical"](word) != word:
            continue
        x, y, first, second = data(word)
        totals[x, y, first % 4, second % 4] += 1
        if len(word) == cutoff and word:
            frontier[x, y, first % 4, second % 4, word[-1]] += 1
    for _ in range(cutoff, radius):
        following = Counter()
        for (x, y, first, second, last), count in frontier.items():
            for letter in source["LETTERS"]:
                if letter == -last:
                    continue
                if abs(letter) == 1:
                    next_x, next_y = x + letter, y
                    next_first = first
                    next_second = second + letter * (y * (y + 1) // 2)
                else:
                    next_x, next_y = x, y + letter // 2
                    next_first = first + (letter // 2) * (x * (x - 1) // 2)
                    next_second = second
                key = (next_x, next_y, next_first % 4, next_second % 4)
                following[(*key, letter)] += count
                totals[key] += count
        frontier = following
    return totals


if __name__ == "__main__":
    conjugator = (2, 1, 1)
    for letter, rotated in ROTATION.items():
        assert artin(substitute(rotated, fold)) == artin(conjugator + fold[letter] + inverse(conjugator))
    rng = Random(152)
    checked = 0
    for _ in range(256):
        prefix = tuple(rng.choice(source["LETTERS"]) for _ in range(rng.randrange(12)))
        suffix = tuple(rng.choice(source["LETTERS"]) for _ in range(rng.randrange(12)))
        boundary = rng.choice(((1,2,-1,-2), (-2,1,2,-1)))
        left = reduce_word(prefix + suffix)
        right = reduce_word(prefix + boundary + suffix)
        relative = reduce_word(left + inverse(right))
        assert data(relative) == tuple(a-b for a,b in zip(data(left), data(right)))
        check_closed(relative)
        checked += 1
    print(f"Checked the two rotation formulas and {checked} original Artin derivatives in each direction.")

    result = forward_counts(23)
    exponent_totals = Counter()
    for (x,y,_,_), count in result.items():
        exponent_totals[x,y] += count
    assert (len(exponent_totals), exponent_totals.total()) == (1105, 167_365_651_248)
    divided = [size for (x,y,_,_), size in result.items() if exponent_totals[x,y] > 750_000_000]
    assert divided and max(divided) < 250_000_000
    print(f"The 1,105 exponent groups have {exponent_totals.total():,} rows at radius 23. "
          f"The largest refined group has {max(divided):,} rows.")
