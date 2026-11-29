"""Find exact trace-one specializations in short products of periodic color blocks."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache, reduce
from itertools import permutations, product
from pathlib import Path
from runpy import run_path
import sys

notes = Path(__file__).resolve().parent
saved_argv = sys.argv
try:
    # Import the exact verifier without invoking its native sweep.
    sys.argv = ["verify_sweep.py", str(Path(__file__))]
    arithmetic = run_path(str(notes / "fold-odd-reflection-sweep/verify_sweep.py"))
finally:
    sys.argv = saved_argv
add, neg, multiply, identity, generators = (
    arithmetic[k] for k in ("add", "neg", "multiply", "identity", "generators")
)
affine = run_path(str(notes / "fold-peripheral-family-pairs/affine_peripheral_search.py"))
solve_affine = affine["solve"]

pairs = tuple("".join(p) for p in permutations("012", 2))
triples = tuple("".join(p) for p in permutations("012"))


@cache
def matrix(word):
    return reduce(multiply, (generators[int(c)] for c in word), identity)


def multiply_polynomials(left, right):
    return arithmetic["ARITH"]["dot"]((left,), (right,))


def eigen_monomials(tile):
    if len(tile) == 2:
        return ((-1, -1), (1, 0), (-1, 1))
    if tile in ("012", "120", "201"):
        return ((-1, -2), (-1, 1))
    return ((-1, 2), (-1, -1))


def scale(p, m):
    return tuple(tuple(multiply_polynomials(p, c) for c in r) for r in m)


def minus_scalar(m, p):
    return tuple(tuple(add(c, neg(p)) if i == j else c for j, c in enumerate(r))
                 for i, r in enumerate(m))


@cache
def projectors(tile):
    roots = eigen_monomials(tile)
    eigenvalues = tuple({degree: sign} for sign, degree in roots)
    m = matrix(tile)
    factors = [minus_scalar(m, p) for p in eigenvalues]
    assert not any(c for r in reduce(multiply, factors, identity) for c in r)
    result = []
    for k, root in enumerate(roots):
        numerator = reduce(multiply, (f for i, f in enumerate(factors) if i != k), identity)
        complement = reduce(multiply_polynomials, (
            add(p, neg(q)) for i, p in enumerate(eigenvalues)
            for j, q in enumerate(eigenvalues) if i < j and k not in (i, j)
        ), {0: (-1)**k})
        result.append((root, scale(complement, numerator)))
    denominator = reduce(multiply_polynomials, (
        add(p, neg(q)) for i, p in enumerate(eigenvalues) for q in eigenvalues[i+1:]
    ), {0: 1})
    return tuple(result), denominator


def translate(p, degree, sign):
    return {d+degree: sign*c for d,c in p.items()}


def declared_terms(tiles, residues):
    blocks = [((None, matrix(tile)),) if r is None else projectors(tile)[0]
              for tile, r in zip(tiles, residues)]
    denominator = reduce(multiply_polynomials, (
        projectors(tile)[1] for tile, r in zip(tiles, residues) if r is not None
    ), {0: 1})
    size = sum(r is not None for r in residues)
    coefficients = {(0,)*size: neg(denominator)}
    for summand in product(*blocks):
        m = reduce(multiply, (term[1] for term in summand), identity)
        tr = add(*(m[i][i] for i in range(3)))
        shift = 0
        sign = 1
        slope = []
        for r, (eigenvalue, _) in zip(residues, summand):
            if r is None:
                continue
            s, d = eigenvalue
            shift += d*r
            sign *= s**r
            slope.append(d*2)
        slope = tuple(slope)
        coefficients[slope] = add(coefficients.get(slope, {}), translate(tr, shift, sign))
    return coefficients, denominator


def divide_binomial(p, root):
    """Divide by t-root when the exact Laurent remainder is zero."""
    if not p:
        return {}
    low = min(p)
    current = 0
    quotient = {}
    for degree in range(max(p), low, -1):
        current = p.get(degree, 0) + root*current
        if current:
            quotient[degree-1] = current
    return quotient if p[low] + root*current == 0 else None


def cancel_common_roots(coefficients):
    for root in (1, -1):
        while any(coefficients.values()):
            divided = {s: divide_binomial(p, root) for s,p in coefficients.items()}
            if any(p is None for p in divided.values()):
                break
            coefficients = divided
    return {(s,d): (c,) for s,p in coefficients.items() for d,c in p.items()}


def integer_product(left,right):
    return tuple(tuple(sum(a*b for a,b in zip(row,column)) for column in zip(*right))
                 for row in left)


@cache
def square_derivative_at_one(word):
    m = matrix(word)
    value = tuple(tuple(sum(p.values()) for p in r) for r in m)
    derivative = tuple(tuple(sum(d*c for d,c in p.items()) for p in r) for r in m)
    product1 = integer_product(value,derivative)
    product2 = integer_product(derivative,value)
    return tuple(a+b for r,s in zip(product1,product2) for a,b in zip(r,s))


def unit_lattice(tiles,residues,size):
    origin = (0,)*size
    basis = tuple(affine["unit"](size,i) for i in range(size))
    constant = square_derivative_at_one(expanded(tiles,residues,origin))
    samples = [square_derivative_at_one(expanded(tiles,residues,vector)) for vector in basis]
    columns = [tuple(a-b for a,b in zip(sample,constant)) for sample in samples]
    for i,row in enumerate(zip(*columns)):
        normal = tuple(affine["dot"](row,direction) for direction in basis)
        rhs = -constant[i]-affine["dot"](row,origin)
        if not any(normal):
            if rhs:
                return None
            continue
        answer = affine["integer_hyperplane"](normal,rhs)
        if answer is None:
            return None
        point,directions = answer
        origin = affine["add"](origin,affine["combine"](point,basis,size))
        basis = tuple(affine["combine"](vector,basis,size) for vector in directions)
    return origin,basis


def trace_one_families(tiles, residues, size):
    lattice = unit_lattice(tiles, residues, size)
    if lattice is None:
        return
    origin,basis = lattice
    terms, _ = declared_terms(tiles,residues)
    restricted = affine["restrict"](cancel_common_roots(terms),origin,basis)
    for _,(base,directions) in solve_affine(restricted,len(basis)):
        yield (affine["add"](origin,affine["combine"](base,basis,size)),
               tuple(affine["combine"](vector,basis,size) for vector in directions))


def expanded(tiles, residues, parameters):
    parameters = iter(parameters)
    word = ""
    for tile, residue in zip(tiles, residues):
        if residue is None:
            word += tile
        else:
            exponent = 2*next(parameters)+residue
            word += (tile if exponent >= 0 else tile[::-1])*abs(exponent)
    return word


def cyclic_reduced(word):
    result = []
    for c in word:
        if result and c == result[-1]:
            result.pop()
        else:
            result.append(c)
    left, right = 0, len(result)
    while right-left > 1 and result[left] == result[right-1]:
        left += 1
        right -= 1
    return "".join(result[left:right])


def ping_pong_class(tile):
    if len(tile) == 3:
        return 2
    return int(set(tile) == {"0","2"})


def sample_family(base, directions, tiles):
    if not directions:
        yield base
        return
    # Use reflections x -> 3j-1/(x-3j). The three absolute eigenvalue types
    # for these tiles lie in the independent fields of the square roots
    # of 13, 10 and 182, and the positive eigenvalue magnitudes exceed one.
    kinds = tuple(ping_pong_class(tile) for tile in tiles)
    slopes = {
        tuple(tuple(sum(e*column[i] for i,e in enumerate(signs) if kinds[i] == kind)
                    for column in directions) for kind in range(3))
        for signs in product((-1,1), repeat=len(base))
    }
    for seed in range(1, len(slopes)**2*len(directions)+2):
        coefficients = tuple(seed**i for i in range(len(directions)))
        values = {tuple(sum(a*b for a,b in zip(row,coefficients)) for row in slope)
                  for slope in slopes}
        if len(values) == len(slopes):
            break
    else:
        raise AssertionError("No separating direction")
    delta = tuple(sum(c*d[i] for c,d in zip(coefficients,directions)) for i in range(len(base)))
    for k in range(len(slopes)):
        yield tuple(b+k*d for b,d in zip(base,delta))


def verify_calibration():
    for step in (1, 2, 3, 4, 6):
        # (t^(step*x) - t^step)^2 has zero value and derivative at one.
        # Its support must still force x=1 even when exponents differ modulo six.
        terms = {((2*step,), 0): (1,), ((step,), step): (-2,), ((0,), 2*step): (1,)}
        assert [result for _, result in solve_affine(terms, 1)] == [((1,), ())]
    for tile in pairs+triples:
        projectors(tile)
    checked = 0
    for tile, other in product(("01", "20", "012", "021"), repeat=2):
        for residue in product(range(2), repeat=2):
            c, denominator = declared_terms((tile, "1", other), (residue[0], None, residue[1]))
            for parameters in ((0,0), (-1,2), (1,-2)):
                word = expanded((tile, "1", other), (residue[0], None, residue[1]), parameters)
                expected = multiply_polynomials(denominator, add(arithmetic["laurent_trace"](word), {0:-1}))
                actual = add(*(translate(p, sum(a*b for a,b in zip(slope,parameters)), 1)
                               for slope,p in c.items()))
                assert actual == expected, (word, actual, expected)
                direct = tuple(sum(d*v for d,v in entry.items())
                               for row in multiply(matrix(word),matrix(word)) for entry in row)
                assert square_derivative_at_one(word) == direct
                checked += 1
    print("calibrated", checked, flush=True)


color_permutations = tuple(str.maketrans("012", p) for p in triples)


def canonical_template(tiles, residues):
    variables = tuple((tile,r) for tile,r in zip(tiles,residues) if r is not None)
    tail = "".join(tile for tile,r in zip(tiles,residues) if r is None)
    candidates = []
    for permutation in color_permutations:
        relabeled = tuple((min(label,label[::-1]),r) for tile,r in variables
                          for label in (tile.translate(permutation),))
        tail_label = tail.translate(permutation)
        for head, end in ((relabeled,tail_label), (relabeled[::-1],tail_label[::-1])):
            if tail:
                candidates.append(head+((end,None),))
            else:
                candidates.extend(head[i:]+head[:i] for i in range(len(head)))
    return tuple(zip(*min(candidates)))


def block_templates(count):
    choices = tuple(tile for tile in pairs+triples if tile < tile[::-1])
    for tiles in product(choices, repeat=count):
        for residues in product(range(2), repeat=count):
            if sum(len(tile)*r for tile,r in zip(tiles,residues)) % 2:
                yield canonical_template(tiles, residues)
            else:
                for c in "012":
                    yield canonical_template(tiles+(c,), residues+(None,))


def verify_small_families():
    checked = 0
    for tiles, residues in set(block_templates(2)):
        families = [affine["rref"]([base + (1,)] + [d + (0,) for d in basis])
                    for base, basis in trace_one_families(tiles, residues, 2)]
        for point in product(range(-2, 3), repeat=2):
            has_trace_one = arithmetic["laurent_trace"](expanded(tiles, residues, point)) == {0: 1}
            assert has_trace_one == any(affine["lies_in_span"](point + (1,), key) for key in families)
            checked += 1
    print(f"Checked {checked} direct bounded comparisons against the solution lattices.", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", choices=(2, 3, 4, 5), type=int, action="append", required=True)
    parser.add_argument("--interval", type=int, nargs=2, metavar=("START", "STOP"),
                        help="check the specified half-open range in deterministic template order")
    args = parser.parse_args()
    verify_calibration()
    verify_small_families()
    collection = sorted({template for count in args.blocks for template in block_templates(count)}, key=repr)
    if args.interval is not None:
        start, stop = args.interval
        if not 0 <= start < stop <= len(collection):
            parser.error(f"interval must lie in [0,{len(collection)}]")
        collection = collection[start:stop]
    print(f"Checking {len(collection)} templates.", flush=True)
    count = Counter()
    for tiles, residues in collection:
        count["templates"] += 1
        bare = "".join(tile*(1 if r is None else r) for tile,r in zip(tiles,residues))
        if sum(arithmetic["laurent_trace"](bare).values()) != 1:
            count["excluded at one"] += 1
            continue
        variables = sum(r is not None for r in residues)
        families = tuple(trace_one_families(tiles,residues,variables))
        count["families"] += len(families)
        count["positive dimension"] += sum(bool(basis) for _,basis in families)
        periodic_tiles = tuple(tile for tile,r in zip(tiles,residues) if r is not None)
        for base,basis in families:
            for parameters in sample_family(base,basis,periodic_tiles):
                word = cyclic_reduced(expanded(tiles,residues,parameters))
                count["sample points"] += 1
                if len(word)>1:
                    assert len(word)%2==1
                    assert arithmetic["laurent_trace"](word)=={0:1}
                    candidate, equal = arithmetic["exact_original_identity"](word)
                    assert candidate and equal
                    output = f"WITNESS {word} {tiles} {residues} {parameters}"
                    print(output, flush=True)
                    return True
        if count["templates"]%64==0:
            print("progress",dict(count),flush=True)
    print("finished",dict(count),flush=True)
    return False


if __name__ == "__main__":
    raise SystemExit(int(main()))
