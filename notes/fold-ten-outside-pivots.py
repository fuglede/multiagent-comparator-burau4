"""Verify the five endpoint eliminations for ten alternating pivots."""

from pathlib import Path
from runpy import run_path

from sympy import expand

root = Path(__file__).resolve().parent
source = run_path(str(root / "fold-six-outside-pivots.py"))
ring, a, h, k, f = (source[name] for name in ("RING", "a", "x", "y", "f"))
A, H, K, _ = ring.symbols
derivatives = source["derivatives"]
check_elimination = source["check_elimination"]
check_original = source["check_original"]

profiles = (
    ((2,1,1,2,-2,-1,-1,-2), 7, 1),
    ((1,2,1,-2,-1,-1,-2,h), -H-3, 3),
    ((1,2,1,-1,-2,-1,h,-k), -H*K, 3),
    ((1,2,1,-k,h,-1,-2,-1), -2*(H+K), 8),
    ((h,-1,-2,-1,1,2,1,-k), -H*K, 3),
)

pairing = run_path(str(root / "fold-outer-pairing-hnn.py"))["pairing"]
for index, (interior, zero_total_value, expected_size) in enumerate(profiles,1):
    # The signed u convention uses the negative of the original
    # pivot exponent at the first, third, and other odd positions.
    powers = tuple(ring(u)*(-1 if i % 2 == 0 else 1)
                   for i,u in enumerate((a,*interior,f)))
    jets = derivatives(powers)
    exponents = tuple(m.as_expr() for m in powers)
    total = sum(exponents[::2])
    constant = sum(exponents[j]*sum(exponents[:j:2]) for j in range(1,len(exponents)-1,2))
    assert total.coeff(A) == -1
    assert expand(constant.subs(A,total+A)-zero_total_value) == 0
    assert check_elimination(powers,jets) == expected_size
    checked = check_original(powers,jets,pairing)
    assert checked == 210
    print(f"Profile {index}: zero rational remainder and {checked} original Artin products.", flush=True)
