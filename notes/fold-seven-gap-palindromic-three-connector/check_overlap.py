"""Exact norm-trick cutoff for the 3/2 overlap polynomial."""

from collections import Counter
from itertools import product


A = (1, 2, 3, 3, 3, 2, 1)
B = (1, 2, 2, 2, 1)
C = (1, 0, 0, -1, 0, -1, 0, 0, 1)
D = (-1, 0, 1, 0, 1, 0, -1)
PHIS = {
    1: (-1, 1), 2: (1, 1), 3: (1, 1, 1), 4: (1, 0, 1),
    5: (1, 1, 1, 1, 1), 6: (1, -1, 1), 7: (1, 1, 1, 1, 1, 1, 1),
    8: (1, 0, 0, 0, 1), 9: (1, 0, 0, 1, 0, 0, 1),
    10: (1, -1, 1, -1, 1), 12: (1, 0, -1, 0, 1),
    14: (1, -1, 1, -1, 1, -1, 1), 18: (1, 0, 0, -1, 0, 0, 1),
}


def trim(poly):
    end = len(poly)
    while end and not poly[end-1]:
        end -= 1
    return tuple(poly[:end])


def multiply(left, right):
    out = [0]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i+j] += a*b
    return trim(out)


def negate(poly):
    return tuple(-c for c in poly)


def add(a,b):
    out = [0]*max(len(a),len(b))
    for i,x in enumerate(a): out[i]+=x
    for i,x in enumerate(b): out[i]+=x
    return trim(out)


def square_weight(poly):
    return sum(x*x for x in poly)


def combined_norm(a,b):
    out = Counter()
    for polynomial in (trim(a),trim(b)):
        for i,x in enumerate(multiply(polynomial, polynomial[::-1])):
            out[i+1-len(polynomial)] += x
    return {degree:x for degree,x in out.items() if x}


def integer_divide(numerator, denominator):
    current = list(numerator)
    quotient = [0]*max(0,len(current)-len(denominator)+1)
    assert denominator[-1] == 1
    while len(current)>=len(denominator):
        high = current[-1]
        offset = len(current)-len(denominator)
        quotient[offset] = high
        for i,v in enumerate(denominator):
            current[i+offset] -= high*v
        current = list(trim(current))
    return trim(quotient),tuple(current)


def check_partitions():
    factors = ((PHIS[1],4),(PHIS[2],2),(PHIS[3],1),(PHIS[4],1),(PHIS[5],1))
    target = multiply(C,D)
    mins = []
    for multiplicities in product(*(range(n+1) for _,n in factors)):
        a,b = (1,),(-1,)
        for (f,n),r in zip(factors,multiplicities):
            for _ in range(r): a = multiply(a,f)
            for _ in range(n-r): b = multiply(b,f)
        if a[0] == -1:
            a,b = negate(a),negate(b)
        assert multiply(a,b)==target
        total_weight = square_weight(a)+square_weight(b)
        assert total_weight>=8
        if combined_norm(a,b)==combined_norm(C,D):
            mins.append((a,b))
    assert set(mins)=={(C,D),(negate(D),negate(C))}
    print('120 factorizations, minimum weight 8, only the expected pair has the required norm')


def cutoff():
    # Pairs have constants +1,-1 after a common sign change.
    target = multiply(C,D)
    states = [((1,),(-1,),2)]
    m = 1
    while m < 13:
        new = []
        desired = target[m] if m<len(target) else 0
        for a,b,weight in states:
            cross = sum(a[i]*b[m-i] for i in range(1,m))
            for x in range(-2,3):
                y = desired-cross+x
                new_weight = weight+x*x+y*y
                if new_weight<=8:
                    new.append((a+(x,),b+(y,),new_weight))
        states = new
        m += 1
        print(f'Length {m}: {len(states)} product prefixes')
        assert states
    assert len(states) == 8
    assert all(weight == 8 and multiply(a,b) == target for a,b,weight in states)
    return m


def cyclotomic_check():
    # A cyclotomic polynomial of degree at most 6 uses only these
    # prime powers, by multiplicativity of Euler's totient.
    orders = set()
    for i,j,k,l in product(range(4),range(3),range(2),range(2)):
        totient = (2**(i-1) if i else 1)*(2*3**(j-1) if j else 1)*4**k*6**l
        if totient <= 6:
            orders.add(2**i*3**j*5**k*7**l)
    assert set(PHIS) == orders
    for order in orders:
        cyclotomic_product = (1,)
        for divisor,poly in PHIS.items():
            if order % divisor == 0:
                cyclotomic_product = multiply(cyclotomic_product,poly)
        assert cyclotomic_product == (-1,) + (0,)*(order-1) + (1,)
    shifted = (0,)+B
    assert add(A,negate(shifted))==PHIS[7]
    alternative=add(A,shifted)
    assert all(integer_divide(alternative,poly)[1] for poly in PHIS.values())
    print('Cyclotomic part is Φ7 exactly when the phase gap is a multiple of 7')


def modular_divide(a, b, p):
    result = [0]*max(0,len(a)-len(b)+1)
    inv = pow(b[-1],-1,p)
    residue = list(a)
    while len(residue)>=len(b):
        degree = len(residue)-len(b)
        c = residue[-1]*inv%p
        result[degree] = c
        for j,d in enumerate(b):
            residue[j+degree] = (residue[j+degree]-c*d)%p
        residue = list(trim(residue))
    return trim(result),tuple(residue)


def modular(poly,p):
    return trim([a%p for a in poly])


def gcd(a,b,p):
    while b:
        a,b = b,modular_divide(a,b,p)[1]
    return modular(tuple(pow(a[-1],-1,p)*c for c in a),p)


def power(base,exponent,modulus,p):
    result = (1,)
    while exponent:
        if exponent%2:
            result = modular_divide(modular(multiply(result,base),p),modulus,p)[1]
        base = modular_divide(modular(multiply(base,base),p),modulus,p)[1]
        exponent//=2
    return result


def possible_degrees(f,p):
    f = modular(f,p)
    derivative = modular([i*c for i,c in enumerate(f)][1:],p)
    if gcd(f,derivative,p)!=(1,):
        return None
    z = (0,1)
    frobenius = z
    degree = 1
    factors = []
    while len(f)-1>=2*degree:
        frobenius = power(frobenius,p,f,p)
        part = gcd(f,modular(add(frobenius,negate(z)),p),p)
        if part != (1,):
            count,leftover = divmod(len(part)-1,degree)
            assert not leftover
            factors.extend([degree]*count)
            f,rem = modular_divide(f,part,p)
            assert not rem
            frobenius = modular_divide(frobenius,f,p)[1]
        degree += 1
    if len(f)>1:
        factors.append(len(f)-1)
    possibilities = {0}
    for degree in factors:
        possibilities |= {prior+degree for prior in possibilities}
    return possibilities,factors



def finite_check():
    for gap in range(1,19):
        polynomial = add((0,)*(gap-1)+A,negate(B))
        while not polynomial[0]:
            polynomial = polynomial[1:]
        if gap % 7 == 0:
            polynomial,remainder = integer_divide(polynomial,PHIS[7])
            assert not remainder
        remaining = set(range(1,len(polynomial)-1))
        witness_primes = []
        for prime in (2,3,5):
            data = possible_degrees(polynomial,prime)
            if data is None:
                continue
            degrees,factors = data
            reduced = remaining & degrees
            if reduced != remaining:
                witness_primes.append((prime,factors))
            remaining = reduced
        assert not remaining,gap
        print(f"Gap {gap}, degree {len(polynomial)-1}, factor degrees by prime {witness_primes}")


def main():
    assert multiply(PHIS[3],PHIS[5]) == A
    assert multiply(multiply(PHIS[2],PHIS[2]),PHIS[4]) == B
    assert multiply(multiply(PHIS[1],PHIS[1]),A) == C
    assert negate(multiply(multiply(PHIS[1],PHIS[1]),B)) == D
    check_partitions()
    cyclotomic_check()
    cutoff()
    finite_check()


if __name__ == '__main__':
    main()
