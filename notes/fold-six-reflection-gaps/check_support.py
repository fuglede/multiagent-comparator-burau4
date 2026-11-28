"""Emit and check the exact integer support abstraction for six odd gaps."""

from argparse import ArgumentParser
from ctypes import CDLL, c_char_p, c_void_p
from ctypes.util import find_library
from pathlib import Path

N = 6
TARGETS = ((1,), (0, 2), (0, 2))


def smt(op, *args):
    return f"({op} {' '.join(map(str, args))})"


def fold(op, values, identity):
    if not values:
        return identity
    return values[0] if len(values) == 1 else smt(op, *values)


def add(*values):
    return fold("+", values, 0)


def subtract(a, b):
    return smt("-", a, b)


def both(*values):
    return fold("and", values, "true")


def odd_parity(*values):
    return fold("xor", values, "false")


def choose(condition, yes, no):
    return smt("ite", condition, yes, no)


def var(base, index):
    return f"{base}{index % N}"


def paths(end):
    result = [(0,)]
    for _ in range(N):
        result = [path + (j,) for path in result for j in TARGETS[path[-1]]]
    return [path for path in result if path[-1] == end]


class Model:
    def __init__(self):
        self.rows = ["(set-logic QF_LIA)"]

    def assert_(self, formula):
        self.rows.append(smt("assert", formula))

    def define(self, name, expr, sort="Int"):
        self.rows.append(f"(define-fun {name} () {sort} {expr})")
        return name

    def declare(self, name, sort="Int"):
        self.rows.append(smt("declare-const", name, sort))
        return name

    def arc_constraints(self):
        for i in range(N):
            for base, lower in (("H", 1), ("L", 1), ("E", 0), ("K", 1)):
                value = self.declare(var(base, i))
                self.assert_(smt(">=", value, lower))
            self.declare(var("A", i))
            self.declare(var("P", i), "Bool")
            self.declare(var("N", i), "Bool")
        self.assert_(odd_parity(*(var(b, i) for b in ("P", "N") for i in range(N))))
        self.assert_(smt("=", var("A", 0), 0))
        for i in range(N):
            pos = self.declare(var("Pos", i))
            neg = self.declare(var("Neg", i))
            turns = add(1, pos, neg)
            large_counts = []
            for count, side, sign in ((pos, "L", "P"), (neg, "H", "N")):
                self.assert_(smt(">=", count, 0))
                large = self.declare(var(side + "Large", i))
                large_counts.append(large)
                self.assert_(smt(">=", large, 0))
                self.assert_(smt("<=", large, count))
                self.assert_(smt("=", var(sign, i), smt("=", smt("mod", count, 2), 0)))
                lower = add(turns, count, large)
                height = var(side, i)
                self.assert_(choose(smt("=", large, 0), smt("=", height, lower),
                                    smt(">=", height, lower)))
            self.assert_(smt("=", var("K", i), add(1, *large_counts)))

    def term(self, rotation, path, upper):
        degrees, negatives, weights = [], [], []
        for offset, (row, column) in enumerate(zip(path, path[1:])):
            if row == 0:
                continue
            i = rotation + offset
            h, l, a = var("H", i), var("L", i), var("A", i)
            if upper:
                exponents = ((h, add(l, a)), (subtract(h, a), l))
                count_even = var("P", i)
            else:
                exponents = ((l, add(subtract(h, a), 1)), (subtract(add(l, a), 1), h))
                count_even = var("N", i)
            degrees.append(exponents[row - 1][int(column == 2)])
            negatives.append(count_even if row == 1 else smt("not", count_even))
            weights.append(var("K", i))
        return add(*degrees), odd_parity(*negatives), add(*weights)

    def endpoint(self, rotation, end, upper):
        prefix = f"{'up' if upper else 'down'}_{rotation}_{end}"
        degrees, negatives, weights = [], [], []
        for i, path in enumerate(paths(end)):
            degree, negative, weight = self.term(rotation, path, upper)
            degrees.append(self.define(f"{prefix}_term{i}_degree", degree))
            negatives.append(self.define(f"{prefix}_term{i}_negative", negative, "Bool"))
            weights.append(self.define(f"{prefix}_term{i}_weight", weight))
        union = degrees[0]
        for i, degree in enumerate(degrees[1:]):
            union = self.define(f"{prefix}_max{i}", choose(smt(">=", union, degree), union, degree))
        leading, second = [], []
        for degree, negative, weight in zip(degrees, negatives, weights):
            at_top = smt("=", degree, union)
            one_behind = smt("=", degree, subtract(union, 1))
            sign = choose(negative, -1, 1)
            leading.append(choose(at_top, sign, 0))
            second_weight = choose(negative, smt("-", weight), weight)
            second.append(choose(at_top, second_weight, choose(one_behind, sign, 0)))
        no_top = self.define(f"{prefix}_no_top", smt("=", add(*leading), 0), "Bool")
        no_second = self.define(f"{prefix}_no_second", smt("=", add(*second), 0), "Bool")
        return union, no_top, no_second

    @staticmethod
    def degree(observed, union, no_top, no_second, diagonal=False):
        exact = subtract(union, choose(no_top, 1, 0))
        bound = subtract(union, 2)
        if diagonal:
            exact = choose(smt(">=", exact, 0), exact, 0)
            bound = choose(smt(">=", bound, 0), bound, 0)
        return choose(both(no_top, no_second), smt("<=", observed, bound),
                      smt("=", observed, exact))

    def build(self):
        self.arc_constraints()
        for i in range(N):
            e, previous = var("E", i), var("E", i - 1)
            for upper in (True, False):
                self.assert_(self.degree(e, *self.endpoint(i, 0, upper), diagonal=True))

            high = self.declare(var("offdiag_hi", i))
            low = self.declare(var("offdiag_lo", i))
            nonzero = [smt("=", add(e, previous), add(high, low))]
            zero = []
            for upper, observed in ((True, high), (False, low)):
                summary = self.endpoint(i, 1, upper)
                nonzero.append(self.degree(observed, *summary))
                zero.extend(summary[1:])
            has_both = both(smt(">", e, 0), smt(">", previous, 0))
            self.assert_(choose(has_both, both(*nonzero), both(*zero)))
        return "\n".join(self.rows + ["(check-sat)", ""])


def check(text):
    library = find_library("z3")
    if not library:
        raise SystemExit("libz3 is unavailable. Replay the emitted SMT-LIB in an exact solver.")
    api = CDLL(library)
    api.Z3_mk_config.restype = c_void_p
    api.Z3_mk_context.argtypes = [c_void_p]
    api.Z3_mk_context.restype = c_void_p
    api.Z3_eval_smtlib2_string.argtypes = [c_void_p, c_char_p]
    api.Z3_eval_smtlib2_string.restype = c_char_p
    api.Z3_del_context.argtypes = [c_void_p]
    api.Z3_del_config.argtypes = [c_void_p]
    config = api.Z3_mk_config()
    context = api.Z3_mk_context(config)
    try:
        return api.Z3_eval_smtlib2_string(context, text.encode()).decode().strip()
    finally:
        api.Z3_del_context(context)
        api.Z3_del_config(config)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--smtlib", type=Path, help="write the solver input instead of running Z3")
    args = parser.parse_args()
    model = Model().build()
    if args.smtlib:
        args.smtlib.write_text(model)
        return
    answer = check(model)
    if answer != "unsat":
        raise SystemExit(f"Expected unsat, obtained {answer!r}")
    print("unsat: six odd gaps are excluded by the exact integer support constraints")


if __name__ == "__main__":
    main()
