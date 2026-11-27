"""Exact matrix and strand-deletion checks for the Proposition 6.7 audit."""

from fractions import Fraction


def freely_reduce(word):
    result = []
    for letter in word:
        if result and result[-1] == -letter:
            result.pop()
        else:
            result.append(letter)
    return tuple(result)


def inverse(word):
    return tuple(-letter for letter in reversed(word))


def commutator(left, right):
    return freely_reduce(left + right + inverse(left) + inverse(right))


def identity(size):
    return tuple(tuple(int(i == j) for j in range(size)) for i in range(size))


def multiply(left, right):
    columns = tuple(zip(*right))
    return tuple(
        tuple(sum(a * b for a, b in zip(row, column)) for column in columns)
        for row in left
    )


def generator(letter, size, t):
    """Column-vector unreduced Burau matrix at a nonzero rational t."""
    matrix = [list(row) for row in identity(size)]
    index = abs(letter) - 1
    if letter > 0:
        block = ((1 - t, 1), (t, 0))
    else:
        block = ((0, 1 / t), (1, (t - 1) / t))
    for row, entries in enumerate(block, index):
        matrix[row][index:index + 2] = entries
    return tuple(tuple(row) for row in matrix)


def burau(word, size, t):
    value = identity(size)
    parameter = Fraction(t)
    for letter in word:
        value = multiply(value, generator(letter, size, parameter))
    return value


def delete_strand(word, deleted):
    """Keep the labels of the original strands while replaying crossings."""
    labels = [1, 2, 3, 4]
    crossings = []
    for letter in word:
        index = abs(letter) - 1
        left, right = labels[index:index + 2]
        if deleted not in (left, right):
            new_generator = index + 1 - (labels.index(deleted) < index)
            crossings.append(new_generator if letter > 0 else -new_generator)
        labels[index:index + 2] = right, left
    assert labels == [1, 2, 3, 4], "strand deletion expects a pure braid"
    return freely_reduce(crossings)


def main():
    x = (3, 2, 1, 1, -2, -3)
    y = (3, 2, 2, -3)
    z = (3, 3)
    three_strand_full_twist = (1, 2) * 3
    double_full_twist = three_strand_full_twist * 2
    push = commutator(x, commutator(y, z))
    witness = commutator(double_full_twist, push)
    assert len(witness) == 72
    assert burau(three_strand_full_twist, 4, -1) == (
        (1, 2, 2, 0), (-2, -3, -2, 0), (2, 2, 1, 0), (0, 0, 0, 1)
    )
    assert burau(double_full_twist, 4, -1) == identity(4)
    assert all(delete_strand(push, strand) == () for strand in range(1, 5))
    assert all(delete_strand(witness, strand) == () for strand in range(1, 5))
    assert all(burau(witness, size, -1) == identity(size) for size in (4, 5))

    row = burau(witness, 4, 2)[0]
    assert row[:2] == (Fraction(2645, 512), Fraction(-207, 128))
    first_coordinate = row[0] - row[1]
    assert first_coordinate == Fraction(3473, 512) != 1

    print("Signed Artin word:", " ".join(map(str, witness)))
    print("All four strand deletions freely reduce to the empty word.")
    print("The unreduced Burau image at t=-1 is the identity in B4 and B5.")
    print(f"At t=2 the first coordinate on e1-e2 is {first_coordinate}.")


if __name__ == "__main__":
    main()
