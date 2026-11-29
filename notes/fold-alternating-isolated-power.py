"""Replay the first nonzero Laurent term for one interior exponent two."""

from itertools import combinations, product
from pathlib import Path
from random import Random
from runpy import run_path

root = Path(__file__).resolve().parent
source = run_path(str(root / "fold-outer-pairing.py"))
pairing = source["pairing"]
dot = source["base"]["arithmetic"]["dot"]
laurent = run_path(str(root / "free-group-ping-pong.py"))
mat = laurent["mat"]


def scale(poly, shift):
    return {degree+shift: coefficient for degree, coefficient in poly.items()}


def check_eigenvectors():
    # z is the reciprocal of lambda. These numerators clear the
    # two denominators of the eigenvectors normalized at coordinate two.
    common = {0: 1, 1: 1, 2: 1}
    left = ({1: 1, 2: 1}, {0: 1, 1: 1}, common)
    right = ({k: -v for k,v in common.items()}, {1: -1, 2: -1, 3: -1},
             {0: 1, 1: 1, 2: 1, 3: 1})
    upper = {-2: -1, -1: -1, 0: -1, 1: 1, 2: 1, 3: 1}
    lower = {-2: 1, -1: 1, 2: -1, 3: -1}
    moving = mat((0, {-2: -1, -1: -1, 1: 1, 2: 1, 3: 1}, upper),
                 ({-1: 1}, 0, 0),
                 (0, lower, {-2: 1, -1: 1, 0: 1, 2: -1, 3: -1}))
    assert tuple(dot(left,column) for column in zip(*moving)) == tuple(scale(p,-2) for p in left)
    assert tuple(dot(row,right) for row in moving) == tuple(scale(p,-2) for p in right)
    assert not dot(left,(right[1],right[0],right[2]))


def original_word(powers):
    result = [2]
    for i, u in enumerate(powers):
        exponent = u if i % 2 else -u
        result.extend([1 if exponent > 0 else -1]*abs(exponent))
        stable = 2 if i % 2 else -2
        result.extend([stable, stable])
    return tuple(result)


def check(powers, position):
    assert powers[position] == 2
    assert all(u < 2 or i == position for i,u in enumerate(powers[1:-1], 1))
    boundaries = [i for i,u in enumerate(powers)
                  if i in (0,len(powers)-1) or i != position and u != 1]
    distance = min(abs(i-position) for i in boundaries)
    multiplicity = sum(abs(i-position) == distance for i in boundaries)
    bound = sum(2+max(-u,0) for u in powers)
    exact = pairing(original_word(powers), 1)
    # The original Artin pairing has an additional factor -(1+t).
    assert max(exact) == bound-distance+1
    assert abs(exact[max(exact)]) == multiplicity


def highest_coefficients(powers, exact, weight):
    degree = sum(2+max(-u,0) for u in powers) + weight
    sign = (-1)**(len(powers)-1+sum(u > 0 for u in powers))
    coefficients = []
    previous = 0
    for offset in range(3):
        k = degree-offset
        previous = -exact.get(k+1,0)-previous
        coefficients.append(previous*sign*(-1)**(k % 2))
    return coefficients


def check_two(powers, exact):
    interior = range(1,len(powers)-1)
    first, second = [i for i in interior if powers[i] >= 2]
    w, v = powers[first]-2, powers[second]-2
    if second-first == 1:
        assert highest_coefficients(powers, exact, max(w,v))[0]
        return
    top, next_term, third = highest_coefficients(powers, exact, w+v)
    if w and v:
        assert top
        return
    assert top == 0
    interior_ones = {i for i in interior if powers[i] == 1}
    adjacent = [{i for i in interior_ones if abs(i-j) == 1} for j in (first,second)]
    if w or v:
        zero, large = (1,first) if w else (0,second)
        choices = sum(abs(i-large) != 1 for i in adjacent[zero])
        assert next_term == choices-2
        return
    bridges = adjacent[0] & adjacent[1]
    assert next_term == -len(bridges)
    if not bridges:
        blocked = sum(abs(i-j) == 1 for i,j in product(*adjacent))
        assert third == (2-len(adjacent[0]))*(2-len(adjacent[1]))-blocked


if __name__ == "__main__":
    check_eigenvectors()
    rng = Random(695)
    for _ in range(360):
        length = rng.randrange(4, 32, 2)
        position = rng.randrange(1,length-1)
        radius = rng.randrange(9)
        powers = [1 if 0 < abs(i-position) <= radius else rng.choice((-3,-2,-1,1))
                  for i in range(length)]
        powers[0], powers[-1] = rng.choice((-4,1,5)), rng.choice((-5,1,4))
        powers[position] = 2
        check(powers, position)
    for length in range(4, 44, 2):
        position = (length-1)//2
        powers = [1]*length
        powers[position] = 2
        check(powers, position)
    print("Verified the two eigenvectors and the predicted Laurent term on 380 original Artin paths.")

    checked = 0
    for positive in combinations(range(6),2):
        for negative in combinations(sorted(set(range(6))-set(positive)),2):
            for p,q,r,s in product((2,3),repeat=4):
                for remaining in product((-1,1),repeat=2):
                    small = iter(remaining)
                    assignments = dict(zip(positive+negative, (p,q,-r,-s)))
                    powers = [3, *[assignments[i] if i in assignments else next(small)
                                   for i in range(6)], -2]
                    exact = pairing(original_word(powers), 1)
                    assert exact
                    check_two(powers, exact)
                    checked += 1
    print(f"Checked the two-large-exponent coefficients on all {checked} eight-pivot profiles.")

    for count in (2,3,4):
        for _ in range(200):
            length = rng.randrange(8,26,2)
            positions = set(rng.sample(range(1,length-1),count))
            powers = [rng.randrange(2,7) if i in positions else rng.randrange(-5,0)
                      for i in range(length)]
            exact = pairing(original_word(powers), 1)
            weight = max(sum(powers[i]-2 for i in chosen)
                         for size in range(count+1)
                         for chosen in combinations(sorted(positions),size)
                         if all(j-i > 1 for i,j in zip(chosen,chosen[1:])))
            bound = sum(2+max(-u,0) for u in powers)+weight
            assert max(exact) >= bound-count+1
    for positive in combinations(range(6),3):
        for magnitudes in product((2,3),repeat=6):
            powers = [2, *[u if i in positive else -u for i,u in enumerate(magnitudes)], -3]
            assert pairing(original_word(powers), 1)
    print("Checked 600 paths with no positive unit pivots and 1,280 three-by-three profiles.")

    for _ in range(180):
        length = rng.randrange(8,26,2)
        positions = rng.sample(range(1,length-1),4)
        powers = [rng.randrange(-5,0) for _ in range(length)]
        for index in positions[:3]:
            powers[index] = rng.randrange(2,8)
        powers[positions[3]] = 1
        assert pairing(original_word(powers), 1)
    print("Checked 180 paths with exactly three eligible pivots and one positive unit pivot.")
