"""Finite exact controls for arbitrary r when c=0 in the 3/2 split."""

from fractions import Fraction

A = (1,3,5,6,5,3,1)
B = (-2,-4,-5,-4,-2)
PHI7 = (1,)*7
PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)


def trim(a):
    stop = len(a)
    while stop and not a[stop-1]:
        stop -= 1
    return tuple(a[:stop])


def add(a,b):
    out = [0]*max(len(a),len(b))
    for p in (a,b):
        for i,c in enumerate(p):
            out[i] += c
    return trim(out)


def multiply(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):
            out[i+j] += c*d
    return trim(out)


def divide(a,b,prime=0):
    out = [0]*max(0,len(a)-len(b)+1)
    a = list(a)
    inverse = pow(b[-1],-1,prime) if prime else 1
    while len(a)>=len(b):
        offset = len(a)-len(b)
        scale = a[-1]*inverse
        if prime:
            scale %= prime
        out[offset] = scale
        for j,c in enumerate(b):
            a[offset+j] -= scale*c
            if prime:
                a[offset+j] %= prime
        a = list(trim(a))
    return trim(out),tuple(a)


def gcd(a,b,prime):
    while b:
        _, rem = divide(a,b,prime)
        a,b = b,rem
    return a


def power(a,n,modulus,prime):
    product = (1,)
    while n:
        if n%2:
            _, product = divide(multiply(product,a),modulus,prime)
        _,a = divide(multiply(a,a),modulus,prime)
        n //= 2
    return product


def modular_degrees(f,prime):
    g = trim(tuple(c%prime for c in f))
    if len(g)!=len(f):
        return None
    derivative = trim(tuple(i*c%prime for i,c in enumerate(g) if i))
    if len(gcd(g,derivative,prime)) != 1:
        return None
    degree = len(f)-1
    z = (0,1)
    frobenius = z
    counts = [0]*(degree+1)
    for k in range(1,degree+1):
        frobenius = power(frobenius,prime,g,prime)
        split = trim(tuple(c%prime for c in add(frobenius,(0,-1))))
        size = len(gcd(g,split,prime))-1
        count,rem = divmod(size-sum(j*counts[j] for j in range(1,k) if k%j==0),k)
        assert not rem and count>=0
        counts[k] = count
    factors = tuple(k for k,count in enumerate(counts) for _ in range(count))
    assert sum(factors)==degree
    return factors


def certify(f):
    assert f[-1]==1
    proper = set(range(1,len(f)-1))
    proof = []
    for prime in PRIMES:
        degrees = modular_degrees(f,prime)
        if degrees is None:
            continue
        subset = {0}
        for n in degrees:
            subset.update(k+n for k in tuple(subset))
        update = proper & subset
        if update != proper:
            proof.append((prime,degrees))
            proper = update
        if not proper:
            break
    assert not proper,(f,proper)
    return proof


def check_prefix():
    u = multiply(A,(1,-2,1))
    v = multiply(B,(1,-2,1))
    assert u == (1,1,0,-1,-2,-1,0,1,1)
    assert v == (-2,0,1,2,1,0,-2)
    weight = sum(c*c for c in (*u,*v))
    assert weight == 24
    target = multiply(u,v)
    states = [((1,),(-2,),5)]
    counts = [1]
    for degree in range(1,11):
        remaining = []
        for a,b,used in states:
            needed = target[degree]-sum(a[i]*b[degree-i] for i in range(1,degree))
            for x in range(-4,5):
                y = needed+2*x
                updated = used+x*x+y*y
                if updated<=weight:
                    remaining.append((a+(x,),b+(y,),updated))
        states = remaining
        counts.append(len(states))
    assert counts == [1,4,12,20,24,24,14,6,2,2,1]
    assert [(trim(a),trim(b),w) for a,b,w in states]==[(u,v,weight)]
    print('Unique length-11 weight-24 prefix',counts)


def norm_quadratic(f):
    value,first,second = (sum(c*(-1)**i*i**order for i,c in enumerate(f)) for order in range(3))
    assert abs(value)==1
    return first*first-value*second


def check_small():
    assert add(A,(0,)+B) == PHI7
    minus = add((0,)+B,tuple(-a for a in A))
    assert minus == (-1,-5,-9,-11,-9,-5,-1)
    cubic = (2,2,2,1)
    quintic = (-1,-1,0,1,1,1)
    for r in range(1,14):
        f = add((0,)*(r-1)+A,B)
        if r==3:
            assert multiply(cubic,quintic)==f
            assert (norm_quadratic(cubic),norm_quadratic(quintic))==(4,-8)
            assert 3**2+Fraction(4*(-8),2)==-7
            print('r=3 has only the split with quartic angular norm coefficient -7',
                  certify(cubic),certify(quintic))
        elif r==7:
            residual,rem = divide(f,PHI7)
            assert not rem
            print('r=7 has Phi7 and one nonreciprocal factor',certify(residual))
        else:
            print(f'r={r} irreducible',certify(f))
    assert Fraction(33,49)**2*(2+2*Fraction(3,7)**2)>1


if __name__=='__main__':
    check_prefix()
    check_small()
