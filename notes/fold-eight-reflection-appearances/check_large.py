"""Exclude the nonunit interior powers with eight chosen-color appearances."""
from ctypes import CDLL, c_char_p, c_void_p
from ctypes.util import find_library
from pathlib import Path

from argparse import ArgumentParser


def smt(op, *args):
    return f"({op} {' '.join(map(str, args))})"


def fold(op, values, empty):
    if not values:
        return empty
    return values[0] if len(values) == 1 else smt(op, *values)


def add(*values):
    return fold("+", values, 0)


def minus(a, b):
    return smt("-", a, b)


def and_(*values):
    return fold("and", values, "true")


def xor(*values):
    return fold("xor", values, "false")


def choose(c, a, b):
    return smt("ite", c, a, b)


def max_expr(a,b):
    return choose(smt(">=",a,b),a,b)


def fmt(base, i, n):
    return f"{base}{i % n}"


def matrix_paths(start, end, n):
    allowed_targets = {0: (1,), 1: (0, 2), 2: (0, 2)}
    paths = [(start,)]
    for _ in range(n):
        paths = [path + (j,) for path in paths for j in allowed_targets[path[-1]]]
    return [path for path in paths if path[-1] == end]


class Model:
    def __init__(self, positive):
        self.n = 7
        self.positive = positive
        self.rows = ["(set-logic QF_LIA)"]

    def var(self, base, i):
        return fmt(base, i, self.n)

    def assert_(self, clause):
        self.rows.append(smt("assert", clause))

    def let(self, name, expr, sort="Int"):
        self.rows.append(f"(define-fun {name} () {sort} {expr})")
        return name

    def variable(self, name, sort="Int"):
        self.rows.append(smt("declare-const", name, sort))
        return name

    def term(self, rotation, path, direction):
        # Rows and columns of B=KS. A swap is applied at the right.
        entry = ("d", "b", "c", "g")
        variables = self.var
        degrees, negations, weights = [], [], []
        for j, (row, col) in enumerate(zip(path, path[1:])):
            if row == 0:
                continue
            i = (rotation+j) % self.n
            name = entry[2*(row-1)+(col==2)]
            h, l, a = [variables(base, i) for base in ("H", "L", "A")]
            if direction == "up":
                deg = {"d": h, "b": add(l, a), "c": minus(h, a), "g": l}[name]
                count_even = variables("P", i)
            else:
                deg = {"d": l, "b": add(minus(h, a), 1),
                       "c": minus(add(l, a), 1), "g": h}[name]
                count_even = variables("N", i)
            degrees.append(deg)
            negations.append(count_even if row == 1 else smt("not", count_even))
            weights.append(variables("K", i))
        return add(*degrees), xor(*negations), add(*weights)

    def endpoint_data(self, rotation, end, direction, start=0):
        label = f"{direction}_{rotation}_{start}_{end}"
        degs, signs, weights = [], [], []
        for i, path in enumerate(matrix_paths(start, end, self.n)):
            degree, sign, weight = self.term(rotation, path, direction)
            degs.append(self.let(f"{label}_term{i}_degree", degree))
            signs.append(self.let(f"{label}_term{i}_negative", sign, "Bool"))
            weights.append(self.let(f"{label}_term{i}_weight", weight))
        union = degs[0]
        for i, degree in enumerate(degs[1:]):
            union = self.let(f"{label}_max{i}", choose(smt(">=", union, degree), union, degree))
        top, second = [], []
        for degree, sign, weight in zip(degs, signs, weights):
            is_top = smt("=", degree, union)
            is_second = smt("=", degree, minus(union, 1))
            lead_sign = choose(sign, -1, 1)
            top.append(choose(is_top, lead_sign, 0))
            second.append(choose(is_top, choose(sign, smt("-", weight), weight),
                                 choose(is_second, lead_sign, 0)))
        top_coeff = self.let(f"{label}_top", add(*top))
        second_coeff = self.let(f"{label}_second", add(*second))
        no_top = self.let(f"{label}_no_top", smt("=", top_coeff, 0), "Bool")
        no_second = self.let(f"{label}_no_second", smt("=", second_coeff, 0), "Bool")
        return union, no_top, no_second

    def degree_constraint(self, observed, union, no_top, no_second, truncate=False):
        endpoint = minus(union, choose(no_top, 1, 0))
        deep_bound = minus(union, 2)
        if truncate:
            endpoint = choose(smt(">=", endpoint, 0), endpoint, 0)
            deep_bound = choose(smt(">=", deep_bound, 0), deep_bound, 0)
        return choose(and_(no_top, no_second), smt("<=", observed, deep_bound),
                      smt("=", observed, endpoint))

    def arc_constraints(self):
        # Rotation places the sole two-T arc first. Its interior exponent
        # has magnitude m. The six remaining arcs each contain a single T.
        m = self.variable("m")
        self.assert_(smt(">=", m, 2))
        for i in range(self.n):
            h = l = 1
            if i == 0:
                h, l = (2, add(m, 2)) if self.positive else (add(m, 2), 2)
            self.let(self.var("H", i), h)
            self.let(self.var("L", i), l)
            self.let(self.var("K", i), 2 if i == 0 else 1)
            self.let(self.var("P", i), "false" if i == 0 and self.positive else "true", "Bool")
            self.let(self.var("N", i), "false" if i == 0 and not self.positive else "true", "Bool")
            if i == 0:
                self.let(self.var("A", i), 0)
            else:
                self.variable(self.var("A", i))
            e = self.variable(self.var("E", i))
            self.assert_(smt(">=", e, 0))
            self.assert_(smt("distinct", e, 1))

    def specializations(self):
        swap = ((0, 1, 0), (1, 0, 0), (0, 0, 1))
        turn = ((1, 0, 0), (0, -3, -4), (0, 2, 3))
        identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        def mul(a, b):
            return tuple(tuple(sum(x*y for x,y in zip(row, col)) for col in zip(*b)) for row in a)

        for i in range(self.n):
            g = identity
            for j in range(self.n):
                factor = swap if (i + j) % self.n == 0 else mul(turn, swap)
                g = mul(g, factor)
            e = self.var("E", i)
            if g[0][0] != 0:
                self.assert_(smt(">", e, 0))
            if g[0][0] != -8:
                self.assert_(smt("distinct", e, 2))
            if g[0][0] == 0:
                self.assert_(smt("distinct", e, 3))

    def axis_transport(self):
        n = self.n
        for i in range(n):
            for field in ("Xhi", "Xlo", "Zhi", "Zlo"):
                self.variable(self.var(field, i))
            self.variable(self.var("Znonzero", i), "Bool")
        self.assert_(smt("=", self.var("Xhi", 0), 0))
        for i in range(n):
            e, prev_e = self.var("E", i), self.var("E", i-1)
            self.assert_(smt("=", self.var("Znonzero", i), smt(">", add(e,prev_e), 0)))
            xhi, xlo = self.var("Xhi", i), self.var("Xlo", i)
            zhi, zlo = self.var("Zhi", i), self.var("Zlo", i)
            self.assert_(smt("=", e, add(xhi,xlo)))
            self.assert_(smt("=", f"offdiag_hi{i}", add(xhi,self.var("Xlo",i-1))))
            self.assert_(smt("=", f"offdiag_lo{i}", add(xlo,self.var("Xhi",i-1))))
            z_span = add(zhi,zlo)
            has_z = self.var("Znonzero",i)
            has_nxt_z = self.var("Znonzero",i+1)
            maximum = choose(smt(">=",e,prev_e),e,prev_e)
            self.assert_(smt("=>", has_z, and_(smt(">=",z_span,1),
                smt("<=",z_span,minus(maximum,1)))))
            self.assert_(smt("=>", smt("distinct",e,prev_e), smt("=",z_span,minus(maximum,1))))
            for up in (True,False):
                height = self.var("H" if up else "L",i)
                other_height = self.var("L" if up else "H",i)
                start = self.var("A",i)
                b = add(other_height,start) if up else add(minus(other_height,start),1)
                c = minus(height,start) if up else minus(add(height,start),1)
                xf,zf = ("Xhi","Zhi") if up else ("Xlo","Zlo")
                x_previous = self.var(xf,i-1)
                x_next = self.var(xf,i+1)
                z_here = self.var(zf,i)
                z_next = self.var(zf,i+1)
                exact_x, other_x = add(height,x_next),add(b,z_next)
                exact_z, other_z = add(c,x_next),add(other_height,z_next)
                def combine(observed, left, right):
                    return choose(smt("=",left,right),smt("<=",observed,left),
                                  smt("=",observed,max_expr(left,right)))
                self.assert_(choose(has_nxt_z,combine(x_previous,exact_x,other_x),
                                    smt("=",x_previous,exact_x)))
                self.assert_(choose(has_z,
                   choose(has_nxt_z,combine(z_here,exact_z,other_z),smt("=",z_here,exact_z)),
                   and_(has_nxt_z,smt("=",exact_z,other_z))))
                inverse_x, inverse_z = add(other_height,x_previous),add(c,x_previous)
                inverse_from_z_x, inverse_from_z_z = add(b,z_here),add(height,z_here)
                self.assert_(choose(has_z,combine(x_next,inverse_x,inverse_from_z_x),
                                    smt("=",x_next,inverse_x)))
                self.assert_(choose(has_nxt_z,
                   choose(has_z,combine(z_next,inverse_z,inverse_from_z_z),smt("=",z_next,inverse_z)),
                   and_(has_z,smt("=",inverse_z,inverse_from_z_z))))

    def build(self):
        self.arc_constraints()
        for i in range(self.n):
            e, prev_e = self.var("E", i), self.var("E", i - 1)
            for direction in ("up", "down"):
                summary = self.endpoint_data(i, 0, direction)
                self.assert_(self.degree_constraint(e, *summary, truncate=True))
                union, no_top, no_second = summary
                self.assert_(smt("=>", smt("=", e, 0), and_(no_top, no_second)))
                prefix = f"{direction}_{i}_0_0"
                span_two = smt("=", e, 2)
                self.assert_(smt("=>", span_two, smt(">=", union, 2)))
                self.assert_(smt("=>", and_(span_two, smt("=", union, 2)),
                    and_(smt("=", prefix+"_top", -1), smt("=", prefix+"_second", -2))))
                self.assert_(smt("=>", and_(span_two, smt("=", union, 3)),
                    smt("=", prefix+"_second", -1)))

            high = self.variable(f"offdiag_hi{i}")
            low = self.variable(f"offdiag_lo{i}")
            for direction, observed in (("up", high), ("down", low)):
                self.assert_(self.degree_constraint(observed, *self.endpoint_data(i, 1, direction)))
            self.assert_(smt("=", add(e, prev_e), add(high, low)))
        self.axis_transport()
        self.specializations()
        return "\n".join(self.rows + ["(check-sat-using (then simplify solve-eqs smt))", ""])


def check(text):
    library = find_library("z3")
    if not library:
        raise SystemExit("libz3 is unavailable. Emit the input with --smtlib.")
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
    parser.add_argument("--smtlib", type=Path, help="write inputs into the given directory")
    args = parser.parse_args()
    for positive in (True, False):
        sign = "positive" if positive else "negative"
        model = Model(positive).build()
        if args.smtlib:
            (args.smtlib / f"interior-{sign}.smt2").write_text(model.replace(
                "(check-sat-using (then simplify solve-eqs smt))", "(check-sat)"))
            continue
        result = check(model)
        if result != "unsat":
            raise SystemExit(f"{sign} interior exponent: expected unsat, got {result!r}")
        print(f"{sign} interior exponent of magnitude at least two: unsat", flush=True)


if __name__ == "__main__":
    main()
