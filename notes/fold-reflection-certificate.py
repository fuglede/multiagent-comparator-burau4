"""Calibrate reflection-square decoding against the original Artin matrices."""

from functools import reduce
from pathlib import Path
from runpy import run_path
from sys import argv

notes = Path(__file__).resolve().parent
saved_argv = argv[:]
try:
    argv[:] = ["verify_sweep", str(Path(__file__))]
    replay = run_path(str(notes / "fold-odd-reflection-sweep/verify_sweep.py"))
finally:
    argv[:] = saved_argv

multiply, burau, free_reduce, identity, generators = (
    replay[key] for key in ("multiply", "burau", "free_reduce", "identity", "generators")
)
zero, one, t = (replay[key] for key in ("zero", "one", "t"))
frame = ((one, zero, one), (zero, zero, {0: 1, 1: 1}), (zero, t, t))
fold = replay["fold"]


def decode(word):
    first = ((), (1,), (-2,))
    second = ((), (-1,), (2,))
    return tuple(letter for a, b in zip(word[::2], word[1::2])
                 for letter in first[a] + second[b])


def main():
    for generator in generators:
        assert multiply(generator, generator) == identity
    for letter, left, right in ((1, 1, 0), (2, 0, 2)):
        normalized = multiply(generators[left], generators[right])
        assert multiply(frame, normalized) == multiply(burau(fold[letter]), frame)

    checked = 0
    words = [(0,), (1,), (2,)]
    for length in range(2, 11):
        words = [word + (color,) for word in words for color in range(3) if color != word[-1]]
        for word in words:
            if word[0] == word[-1]:
                continue
            decoded = decode(word + word)
            assert decoded and decoded == free_reduce(decoded)
            original = burau(tuple(artin for letter in decoded for artin in fold[letter]))
            normalized = reduce(multiply, (generators[color] for color in word), identity)
            squared = multiply(normalized, normalized)
            assert multiply(frame, squared) == multiply(original, frame)
            assert original != identity
            checked += 1
    assert checked == 2046
    print(f"Verified both matrix frames and the free decoding for {checked} cyclically reduced lists.")


if __name__ == "__main__":
    main()
