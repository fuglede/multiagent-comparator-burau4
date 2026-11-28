"""Compare the width-two result with Fullarton–Shadrach's exact lane evaluator."""

import argparse
from pathlib import Path
from runpy import run_path


def expected_parameters(n):
    return 3 * n, n, n + 1, n + 1, 2 * n


def expected_polynomial(n):
    positive = {-1 - 2 * index: 1 for index in range(n // 2)}
    negative = {-n - 3 - 2 * index: -1 for index in range(n // 2)}
    return positive | negative


def width_two_connector(weights):
    left_band = min(weights[8], weights[9])
    right_band = weights[12]
    return sum(weights[index] == 0 for index in (8, 9, 12)) == 1 and (
        (left_band, right_band) in ((0, 2), (2, 0))
    )


def value_at_minus_one(polynomial):
    return sum(coefficient if exponent % 2 == 0 else -coefficient
               for exponent, coefficient in polynomial.items())


def replay_prefix(replay, bound):
    connected = [0, 0]
    for n in range(2, bound + 1, 2):
        balanced = []
        for parameters in set(replay["representative_weights"](n)):
            if not replay["eligible"](parameters, n):
                continue
            weights = replay["track_weights"](*parameters)
            if not width_two_connector(weights):
                continue
            polynomial = replay["arc_polynomial"](weights, n)
            if polynomial is None:
                continue
            connected[weights[12] == 0] += 1
            if value_at_minus_one(polynomial) != 0:
                continue
            balanced.append(parameters)
            assert polynomial == expected_polynomial(n)
        assert balanced == [expected_parameters(n)], (n, balanced)
    print(f"Through {bound} intersections checked {connected[0]} right-band and "
          f"{connected[1]} left-band connected width-two tracks.")


def replay_sample(replay, n):
    parameters = expected_parameters(n)
    assert replay["eligible"](parameters, n)
    weights = replay["track_weights"](*parameters)
    assert weights[9] == 0 and weights[12] == 2 and weights[8] > 0
    assert width_two_connector(weights)
    polynomial = replay["arc_polynomial"](weights, n)
    assert polynomial == expected_polynomial(n)
    assert value_at_minus_one(polynomial) == 0
    print(f"{n} intersections: the unique balanced line has {len(polynomial)} terms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, default=Path("notes/arc-pair-search.py"))
    parser.add_argument("--bound", type=int, default=28)
    parser.add_argument("--sample", type=int, nargs="*", default=[2002, 2012, 2100, 2500])
    args = parser.parse_args()
    assert args.bound >= 2
    replay = run_path(str(args.replay))
    replay_prefix(replay, args.bound)
    for n in args.sample:
        replay_sample(replay, n)


if __name__ == "__main__":
    main()
