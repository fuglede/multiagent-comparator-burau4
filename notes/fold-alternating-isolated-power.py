"""Replay the first nonzero Laurent term for one interior exponent two."""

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
