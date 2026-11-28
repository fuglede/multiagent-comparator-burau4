"""Replay the unbounded five-gap support obstruction in exact linear arithmetic."""

from argparse import ArgumentParser
from ctypes import CDLL, c_char_p, c_void_p
from ctypes.util import find_library
from shutil import which
from subprocess import run


def var(name, i):
    return f"{name}{i % 5}"


def maximum(a, b):
    return f"(ite (>= {a} {b}) {a} {b})"


def constraints(proof=False):
    lines = ["(set-logic QF_LRA)"]
    if proof:
        lines.append("(set-option :produce-proofs true)")
    for name in ("h", "l", "phase", "height"):
        for i in range(5):
            variable = var(name, i)
            lines.append(f"(declare-const {variable} Real)")
            if name != "phase":
                lower_bound = 0 if name == "height" else 1
                lines.append(f"(assert (>= {variable} {lower_bound}))")

    def define(name, expression):
        lines.append(f"(define-fun {name} () Real {expression})")
        return name

    high_total = define("H", "(+ h0 h1 h2 h3 h4)")
    low_total = define("L", "(+ l0 l1 l2 l3 l4)")
    lines.append("(assert (= (+ phase0 phase1 phase2 phase3 phase4) (- H L)))")
    for i in range(5):
        define(var("upperOffset", i), f"(- {var('phase', i)} {var('l', i+2)})")
        define(var("lowerOffset", i), f"(- 0 (+ {var('h', i+2)} {var('phase', i)}))")
    for i in range(5):
        phase = var("phase", i+3)
        height = var("height", i)
        upper_base = f"(+ (- {low_total} {var('l', i)}) {phase})"
        lower_base = f"(- (- {high_total} {var('h', i)}) {phase})"
        for direction, base in (("upper", upper_base), ("lower", lower_base)):
            a, b = var(direction + "Offset", i), var(direction + "Offset", i+1)
            endpoint = define(var(direction, i), f"(+ {base} {maximum('0', maximum(a, b))})")
            tie = (f"(or (and (= {a} 0) (<= {b} 0)) "
                   f"(and (= {b} 0) (<= {a} 0)) "
                   f"(and (= {a} {b}) (>= {a} 0)))")
            deep = (f"(or (and (= {a} 0) (= {b} (- 1))) "
                    f"(and (= {b} 0) (= {a} (- 1))) "
                    f"(and (= {a} {b}) (> {a} 0)))")
            lines.append(f"(assert (or {deep} (>= {height} (- {endpoint} (ite {tie} 1 0)))))")
        middle_widths = " ".join(var(name, i+j) for name in ("h", "l") for j in (1, 2, 3))
        upper_excess = maximum("0", var("upperOffset", i))
        lower_excess = maximum("0", var("lowerOffset", i))
        lines.append(f"(assert (<= (+ {var('height', i-1)} {height}) "
                     f"(+ {middle_widths} {upper_excess} {lower_excess})))")

    lines.append("(check-sat)")
    if proof:
        lines.append("(get-proof)")
    return "\n".join(lines) + "\n"


def solve(text):
    if executable := which("z3"):
        return run([executable, "-in"], input=text, text=True, capture_output=True, check=True).stdout
    if not (library := find_library("z3")):
        raise SystemExit("Install the Z3 executable or shared library to replay exact QF_LRA.")
    api = CDLL(library)
    api.Z3_mk_config.restype = c_void_p
    api.Z3_del_config.argtypes = [c_void_p]
    api.Z3_mk_context.argtypes = [c_void_p]
    api.Z3_mk_context.restype = c_void_p
    api.Z3_del_context.argtypes = [c_void_p]
    api.Z3_eval_smtlib2_string.argtypes = [c_void_p, c_char_p]
    api.Z3_eval_smtlib2_string.restype = c_char_p
    config = api.Z3_mk_config()
    context = api.Z3_mk_context(config)
    api.Z3_del_config(config)
    try:
        return api.Z3_eval_smtlib2_string(context, text.encode()).decode()
    finally:
        api.Z3_del_context(context)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--smt2", action="store_true", help="emit the exact SMT-LIB problem")
    parser.add_argument("--proof", action="store_true", help="request the solver's proof")
    args = parser.parse_args()
    text = constraints(args.proof)
    if args.smt2:
        print(text, end="")
        return
    result = solve(text)
    if result.splitlines()[0] != "unsat":
        raise SystemExit(f"Expected an unsatisfiable linear support system, received {result!r}.")
    print(result if args.proof else "The five-gap support system is unsatisfiable over the reals.")


if __name__ == "__main__":
    main()
