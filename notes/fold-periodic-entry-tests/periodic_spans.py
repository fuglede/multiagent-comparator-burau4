"""Free and cyclic reduction of products of short periodic spans."""

from collections import deque
from math import lcm


def matching(prefix, suffix, limit):
    head, head_start, _ = prefix
    tail, tail_start, tail_length = suffix
    for index in range(min(limit, lcm(len(head), len(tail)))):
        head_letter = head[(head_start + index) % len(head)]
        tail_letter = tail[(tail_start + tail_length - 1 - index) % len(tail)]
        if head_letter != tail_letter:
            return index
    return limit


def reduce_blocks(tiles, residues, parameters):
    stack = deque()
    values = iter(parameters)
    for tile, residue in zip(tiles, residues):
        exponent = 1 if residue is None else 2 * next(values) + residue
        if exponent < 0:
            tile = tile[::-1]
        start, length = 0, abs(exponent) * len(tile)
        while stack and length:
            last_tile, last_start, last_length = stack[-1]
            canceled = matching((tile, start, length), stack[-1], min(length, last_length))
            if canceled == 0:
                break
            start += canceled
            length -= canceled
            if canceled == last_length:
                stack.pop()
            else:
                stack[-1] = last_tile, last_start, last_length - canceled
                break
        if length:
            stack.append((tile, start, length))

    total = sum(length for _, _, length in stack)
    while total > 1:
        first_tile, first_start, first_length = stack[0]
        last_tile, last_start, last_length = stack[-1]
        canceled = matching(stack[0], stack[-1], min(first_length, last_length, total // 2))
        if canceled == 0:
            break
        if len(stack) == 1:
            stack.clear()
            remaining = first_length - 2 * canceled
            if remaining:
                stack.append((first_tile, first_start + canceled, remaining))
        else:
            if canceled == first_length:
                stack.popleft()
            else:
                stack[0] = first_tile, first_start + canceled, first_length - canceled
            if canceled == last_length:
                stack.pop()
            else:
                stack[-1] = last_tile, last_start, last_length - canceled
        total -= 2 * canceled
    return total, tuple(stack)


def spell(spans):
    return "".join(tile[(start + index) % len(tile)]
                   for tile, start, length in spans for index in range(length))
