"""Exact block, prefix-energy, and Toeplitz checks for the separated case."""

from itertools import permutations, product
from pathlib import Path
from runpy import run_path

from flint import fmpz_poly


previous = Path(__file__).resolve().parents[1] / "fold-seven-gap-three-two-small-end-differences" / "check.py"
engine = run_path(str(previous))
coeffs, sparse, weight, normalized, failure_size = (
    engine[name] for name in ("coeffs", "sparse", "weight", "normalized", "failure_size")
)
norm, add, scale = (engine[name] for name in ("norm", "add", "scale"))
z = fmpz_poly([0,1])
C = -(z**3-1)**2
D = -(z**2-1)**2*(z**2+1)
E = -(z**2+z+1)*D


def prefix_minimum(U, V, length=18):
    target = coeffs(U*V)
    sign = target[0]
    assert abs(sign) == 1
    states = [((1,),(sign,),2)]
    for j in range(1,length):
        options = []
        desired = target[j] if j < len(target) else 0
        for a,b,used in states:
            cross = sum(a[i]*b[j-i] for i in range(1,j))
            for x in range(-4,5):
                y = desired-cross-sign*x
                cost = used+x*x+y*y
                if cost <= 20:
                    options.append((a+(x,),b+(y,),cost))
        states = options
    return min(cost for _,_,cost in states)


def wrong_factor_tests(U, V, M):
    content, factors = (U*V).factor()
    target_norm = add(norm(sparse(U)),norm(sparse(V)),norm(sparse(M)))
    expected = {normalized(U,V),normalized(V,U)}
    degrees_checked = set()
    powers = [[f**i for i in range(m+1)] for f,m in factors]
    for choice in product(*(range(len(p)) for p in powers)):
        a,b = fmpz_poly([1]),fmpz_poly([content])
        for n,trial in zip(choice,powers):
            a *= trial[n]
            b *= trial[-n-1]
        if weight(a)+weight(b)>20 or normalized(a,b) in expected:
            continue
        h = add(target_norm,scale(norm(sparse(a)),-1),scale(norm(sparse(b)),-1))
        k = failure_size(h)
        assert k is not None
        degrees_checked.add(k)
    assert degrees_checked
    return max(degrees_checked)


def main():
    assert tuple(map(weight,(C,D,E))) == (6,4,10)
    assert (norm(sparse(C))[3],norm(sparse(D))[4],norm(sparse(E))[1]) == (-4,-2,6)
    assert 140*2**12 == 573_440
    assert 140-16 > 15*2**3 == 120
    expected = {(0,1):(8,48), (0,2):(14,9), (1,2):(12,14)}
    blocks = (C,D,E)
    for i,j in permutations(range(3),2):
        U,V,M = (blocks[k] for k in (i,j,3-i-j))
        result = prefix_minimum(U,V),wrong_factor_tests(U,V,M)
        assert result == expected[tuple(sorted((i,j)))], (i,j,result)
        print(f"Outer blocks {(i,j)}: prefix weight at least {result[0]}, Toeplitz sizes <= {result[1]}.")


if __name__ == "__main__":
    main()
