"""Finite exact decision procedure for one normalized three/two phase pair."""

from argparse import ArgumentParser
from itertools import product

from flint import acb_poly, ctx, fmpq, fmpz_poly
from sympy import Matrix, Poly, QQ, Symbol, cancel, diag, eye, fraction, invert, zeros

from scan_pairs import add, bar, d, delta, divisors, exact_quotient
from scan_pairs import factoring, multiply, norm, norm_factors, s, scale, shift


z = Symbol("z")
S = Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
I = eye(3)


def expression(f):
    return sum(c*z**e for e,c in f.items())


sd, dd, Delta, q0 = expression(s), expression(d), expression(delta), 1+z
J = diag(1, 1, sd)
T = Matrix([[1, 0, 0], [0, dd, sd*(1+1/z)], [0, 1+z, -dd]])
T2 = T[1:, 1:]


def poly(f):
    return Poly(f, z, domain=QQ)


def conjugate(f):
    return f.subs(z, 1/z)


def star(matrix):
    return matrix.T.applyfunc(conjugate)


def simplified(matrix):
    return matrix.applyfunc(cancel)


def unitary_inverse(matrix):
    return simplified(diag(1,1,1/sd) * star(matrix) * J)


def coefficients(f):
    a,b = map(poly, fraction(cancel(f)))
    terms = b.terms()
    if len(terms) != 1:
        return None
    (shift,), scalar = terms[0]
    result = {}
    for (e,), c in a.terms():
        quotient = c/scalar
        if quotient.q != 1:
            return None
        if quotient:
            result[e-shift] = int(quotient)
    return result


def integral_matrix(M):
    return all(coefficients(entry) is not None for entry in M)


def algebraic_residue(expr, P):
    a,b = map(poly, fraction(cancel(expr)))
    b = b.rem(P)
    if b.is_zero:
        raise ZeroDivisionError("specialization denominator vanishes")
    return (a.rem(P)*invert(b,P)).rem(P)


def as_ball_polynomial(P):
    return acb_poly([fmpq(int(c.p),int(c.q)) for c in reversed(P.all_coeffs())])


def outside_embedding(factors):
    """Return an irreducible root polynomial with a certified exterior root."""
    precision = 64
    while True:
        ctx.prec = precision
        for f in factors:
            roots = fmpz_poly([f.get(i,0) for i in range(max(f)+1)]).complex_roots()
            if any(abs(root) > 1 for root,_ in roots):
                return poly(expression(f))
        precision *= 2


def pin_power(target, P, sign):
    """Find the integer m with target = sign*z^m in Q[z]/(P), if it exists."""
    try:
        residue = algebraic_residue(target/sign, P)
    except ZeroDivisionError:
        return None
    if residue.is_zero:
        return None
    polynomial = fmpz_poly([int(c) for c in reversed(P.clear_denoms(convert=True)[1].all_coeffs())])
    precision = 64
    while True:
        ctx.prec = precision
        residue_poly = as_ball_polynomial(residue)
        bounds = [(abs(root),abs(residue_poly(root))) for root,_ in polynomial.complex_roots()]
        exterior = [(r,q) for r,q in bounds if r > 1 and q > 0]
        if exterior:
            radius, modulus = exterior[0]
            break
        precision *= 2
    bound, upper = 1, modulus.upper() + (1/modulus).upper() + 1
    while not radius**bound > upper:
        bound *= 2

    positive = negative = poly(1)
    inverse_z = invert(poly(z),P)
    if residue == positive:
        return 0
    for j in range(1,bound):
        positive = (positive*poly(z)).rem(P)
        negative = (negative*inverse_z).rem(P)
        if positive == residue:
            return j
        if negative == residue:
            return -j
    return None


def A(a):
    return diag(z**(-a),z**a,1)


def plane_A(a):
    return diag(z**a,1)


def connector(phases):
    value = S
    for phase in phases:
        value = simplified(value*A(phase)*T*A(-phase)*S)
    return value


def span(entry):
    terms = coefficients(entry)
    return max(terms)-min(terms) if terms else -1


def degree(entry):
    return max(coefficients(entry))


def positive_compositions(total, count):
    if count == 0:
        if not total:
            yield ()
        return
    for head in range(1,total-count+2):
        for tail in positive_compositions(total-head,count-1):
            yield (head, *tail)


def arc_interiors(width, minimum):
    for n in range(max(1,minimum),width//2+1):
        for magnitudes in positive_compositions(width-2*n,n-1):
            for signs in product((-1,1),repeat=n-1):
                yield tuple(sign*x for sign,x in zip(signs,magnitudes))


def core_arc(powers):
    result = T2
    for m in powers:
        result = simplified(result*plane_A(m)*T2)
    return result


def arc_membership(block, minimum):
    if minimum == 0 and block == eye(2):
        yield (0,)
    width=span(block[1,1])
    for powers in arc_interiors(width,minimum):
        core=core_arc(powers)
        if degree(core[1,1]) != degree(block[1,1]) or not coefficients(block[0,1]):
            continue
        left=degree(block[0,1])-degree(core[0,1])
        right=-left-sum(powers)
        if simplified(plane_A(left)*core*plane_A(right)) == block:
            yield (left,*powers,right)


def matrix_axes(r,c,include_units):
    pl = add(multiply(d,d),scale(shift(multiply(d,delta),r),-1))
    ql = shift(delta,c)
    w = add(bar(ql),scale(pl,-1))
    pq = multiply(pl,ql)
    alpha_poly=poly(z**4+2*z**3+z**2+2*z+1)
    g=dd*dd*(2-dd*dd)
    p,q=expression(pl),expression(ql)
    u=Matrix([conjugate(q),dd,-dd*q0])
    n=Matrix([0,sd*conjugate(u[2]),-conjugate(u[1])])
    e1=Matrix([1,0,0])

    for al in divisors(factoring(w)[1]):
        bl=bar(exact_quotient(w,al))
        if not include_units and (len(al)==1 or len(bl)==1):
            continue
        E=exact_quotient(add({0:2},scale(add(norm(al),norm(bl),pq,bar(pq)),-1)),s)
        if not E:
            continue
        a,b=expression(al),expression(bl)
        for f in norm_factors(E):
            eta0=sd*expression(f)
            denominator = eta0*conjugate(q0)
            if algebraic_residue(denominator,alpha_poly).is_zero:
                continue
            for sign in (-1,1):
                exponent=pin_power((b-q*a)/denominator,alpha_poly,sign)
                if exponent is None:
                    continue
                eta=sign*z**exponent*eta0
                axis=simplified(a*e1+(b-q*a)*(u-conjugate(q)*e1)/g+eta*n/(sd*g))
                if not integral_matrix(axis) or cancel((star(axis)*J*axis)[0]-2):
                    continue
                G=simplified(I-axis*star(axis)*J)
                assert (G*u)[0].expand() == p.expand()
                yield G


def companion(v):
    return Matrix([sd*conjugate(v[1]),-conjugate(v[0])])


def recover(r,c,G,minimum):
    Q = connector((0,-c))
    Qinv = unitary_inverse(Q)
    v=simplified(G*Qinv[:,0])[1:,:]
    v0=Matrix([Delta,dd*q0*(dd+z**(-r))])
    U=Matrix.hstack(v0,companion(v0))
    M0=Matrix.hstack(v,zeros(2,1))*U.adjugate()
    M1=Matrix.hstack(zeros(2,1),companion(v))*U.adjugate()
    vr=coefficients(1+dd**4+dd**3*(z**r+z**(-r)))
    beta=outside_embedding([f for f,_ in factoring(vr)[1]])
    divisor=cancel(Delta*expression(vr))
    for sign in (-1,1):
        nonzero_index=next((i for i,entry in enumerate(M1)
                            if not algebraic_residue(entry,beta).is_zero),None)
        if nonzero_index is None:
            continue
        k=pin_power(-M0[nonzero_index]/M1[nonzero_index],beta,sign)
        if k is None:
            continue
        W=simplified(-(M0+sign*z**k*M1)/divisor)
        if not integral_matrix(W):
            continue
        cases=[None] if minimum == 0 else []
        cases.extend(arc_interiors(span(W[1,1]),minimum))
        for powers in cases:
            core = eye(2) if powers is None else core_arc(powers)
            a3=degree(core[1,1])-degree(W[1,1])
            a2=2*a3+k
            H2=simplified(z**a3*W*plane_A(-a2))
            if powers is None:
                if H2 != eye(2):
                    continue
                hword=(0,)
            elif not coefficients(H2[0,1]):
                continue
            else:
                left=degree(H2[0,1])-degree(core[0,1])
                right=-left-sum(powers)
                if simplified(plane_A(left)*core*plane_A(right)) != H2:
                    continue
                hword=(left,*powers,right)
            H=diag(1,H2)
            P=connector((a3+r,a2,a3))
            if simplified(H*P-G*Qinv)[:,0] != zeros(3,1):
                continue
            K=simplified(unitary_inverse(P)*unitary_inverse(H)*G*Qinv)
            if not integral_matrix(K) or K[:1,:] != Matrix([[1,0,0]]) or K[:,:1] != Matrix([1,0,0]):
                continue
            for kword in arc_membership(K[1:,1:],minimum):
                yield (a3+r,a2,a3),hword,kword


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("r",type=int)
    parser.add_argument("c",type=int)
    parser.add_argument("--test-units",action="store_true")
    args=parser.parse_args()
    if args.r==args.c==0:
        raise SystemExit("The all-zero phase pair is excluded by the equal-phase result.")
    axes=list(matrix_axes(args.r,args.c,args.test_units))
    print("exact integral axes:",len(axes))
    for G in axes:
        for result in recover(args.r,args.c,G,0 if args.test_units else 2):
            print("recovered",result)


if __name__=="__main__":
    main()
