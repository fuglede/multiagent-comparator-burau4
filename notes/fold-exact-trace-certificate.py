"""Emit integer coefficient data for the Lean reflection trace checker."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from runpy import run_path

local = run_path(str(Path(__file__).with_name("modular-witnesses.py")))
multiply, identity = local["multiply"], local["IDENTITY"]


def polynomial(coefficients):
    return {degree: c for degree, c in enumerate(coefficients) if c}


def matrix(*rows):
    return tuple(tuple(polynomial(p) for p in row) for row in rows)


reflectors = (
    matrix(([], [0, 0, 1], []), ([0, 0, 1], [], []), ([], [], [0, 0, 1])),
    matrix(([], [0, -1], []), ([0, 0, 0, -1], [], []), ([], [], [0, 0, 1])),
    matrix(([0, 0, 1], [], []), ([], [0, 1, -1, 1], [-1, 1, -1, 1]),
           ([], [0, 0, 1, -1], [0, -1, 1, -1])),
)


def lean_coefficients(poly):
    return "[" + ", ".join(str(poly.get(k, 0)) for k in range(max(poly, default=-1) + 1)) + "]"


def lean_matrix(value):
    return "!![" + "; ".join(", ".join(map(lean_coefficients, row)) for row in value) + "]"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="an odd reflection word in colors 0, 1, and 2")
    args = parser.parse_args()
    word = args.word
    if len(word) % 2 != 1 or set(word) - set("012"):
        parser.error("require an odd word in 0, 1, and 2")

    value = identity
    prefixes = []
    for letter in word:
        value = multiply(value, reflectors[int(letter)])
        prefixes.append(value)
    trace = Counter()
    for i in range(3):
        trace.update(value[i][i])
    accepted = {d: c for d, c in trace.items() if c} == {2*len(word): 1}
    colors = ("none", "some false", "some true")

    print("import Proofs.ReflectionTraceCertificate")
    print("open Burau4 ReflectionTraceCertificate")
    print("set_option maxHeartbeats 20000000")
    print("set_option maxRecDepth 32768")
    print("namespace ReflectionCertificateData")
    print("def word : List ReflectionWords.Color := [" +
          ", ".join(colors[int(c)] for c in word) + "]")
    previous = "identityCode"
    for i, (letter, prefix) in enumerate(zip(word, prefixes), 1):
        name = f"prefix{i}"
        print(f"def {name} : Code := " + lean_matrix(prefix))
        print(f"theorem step{i} : ValidStep {previous} ({colors[int(letter)]}) {name} :=")
        print("  by decide +kernel")
        previous = name
    print(f"theorem steps : ProductSteps identityCode word {previous} := by")
    print("  unfold word")
    print("  exact " + "\n    ".join(f"(.cons step{i}" for i in range(1, len(word) + 1)))
    print(f"    (.nil {previous})" + ")" * len(word))
    relation = "=" if accepted else "≠"
    print(f"theorem checked : trim (traceCode {previous}) {relation}")
    print("    ReflectionTraceCertificate.monomial (2*word.length) :=")
    print("  by decide +kernel")
    if accepted:
        print("theorem trace_one : (ReflectionWords.eval word).val.trace = 1 :=")
        print(f"  eval_trace_eq_one_of_steps word {previous} steps checked")
        if len(word) >= 3 and all(a != b for a, b in zip(word, word[1:] + word[:1])):
            print("theorem unfaithful : ∃ b : Braid, b ≠ 1 ∧ rho b = 1 :=")
            print(f"  unfaithful_of_steps word {previous} (by decide) (by decide) (by decide)")
            print("    (by decide) steps checked")
    print("end ReflectionCertificateData")


if __name__ == "__main__":
    main()
