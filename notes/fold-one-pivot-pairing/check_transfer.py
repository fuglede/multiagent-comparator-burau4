"""Check the five-edge transfer and mode expansions over the exact Laurent ring."""

from five_edge_powers import B, BI, DOT, MUL, ONE, POWER_MODES, S, STABLE, UNIT, coefficients, signs_and_pivots, s

BUR, FOLD, RED, SUBST, pairing = (
    S['outer'][name] for name in ('BUR', 'FOLD', 'RED', 'SUBST', 'pairing')
)

ADD = S['polynomial_add']


def bar(poly):
    return {-k: c for k,c in poly.items()}


def times(a,b):
    return DOT((a,), (b,))


def scale(r,vec):
    return tuple(times(r,x) for x in vec)


def sumvec(a,b,factor=1):
    return tuple(ADD(x,y,factor) for x,y in zip(a,b))


def inner(a,b):
    return DOT(tuple(bar(x) for x in a), (b[0],b[1],times(s,b[2])))


def divide_s(poly):
    remainder,quotient = dict(poly),{}
    maximum = max(poly,default=0)
    while remainder:
        degree = min(remainder)
        assert degree+2 <= maximum
        coefficient = remainder.pop(degree)
        quotient[degree+1] = coefficient
        remainder = ADD(remainder,{degree+2:coefficient},-1)
    return quotient


def matrix_power(pivot, exponent):
    sign = (-1)**(exponent%2)
    value = tuple(tuple({} for _ in range(3)) for _ in range(3))
    for slope,matrix in POWER_MODES[pivot]:
        value = tuple(sumvec(row,scale({slope*exponent:sign if slope else 1},next_row))
                      for row,next_row in zip(value,matrix))
    return value


def column(matrix,i):
    return tuple(row[i] for row in matrix)


def check(signs,pivots,exponents):
    matrix = STABLE[signs[0]]
    vertices = [UNIT,column(matrix,0)]
    normal = ({},{},ONE) if signs[0]==1 else column(BI,2)
    for i,(pivot,exponent) in enumerate(zip(pivots,exponents)):
        matrix = MUL(MUL(matrix,matrix_power(pivot,exponent)),STABLE[signs[i+1]])
        vertices.append(column(matrix,0))
    ps,qs = [],[]
    for left,middle,right in zip(vertices,vertices[1:],vertices[2:]):
        assert not inner(left,middle) and not inner(middle,right)
        assert not inner(left,normal) and not inner(middle,normal) and inner(normal,normal)==s
        p,q = inner(left,right), divide_s(inner(normal,right))
        assert sumvec(scale(p,left),scale(q,normal)) == right
        assert ADD(times(p,bar(p)),times(s,times(q,bar(q)))) == ONE
        z = divide_s(normal[0])
        assert ADD(times(p,left[0]),times(s,times(q,z))) == right[0]
        normal = sumvec(scale(bar(p),normal),scale(times(s,bar(q)),left),-1)
        assert ADD(times(bar(p),z),times(bar(q),left[0]),-1) == divide_s(normal[0])
        ps.append(p)
        qs.append(q)
    p1,p2,p3,p4 = ps
    q1,q2,q3,q4 = qs
    term1 = times(p4,times(q2,bar(q1)))
    term2 = times(q4,times(bar(q3),p1))
    term3 = times(q4,times(bar(p3),times(bar(p2),bar(q1))))
    assert times({k:-v for k,v in s.items()},ADD(ADD(term1,term2),term3)) == vertices[-1][0]

    terms = coefficients(signs,pivots,tuple(x%2 for x in exponents))
    packed = tuple((x-x%2)//2 for x in exponents)
    exact = {degree:c for (_,degree),(c,) in S['evaluation'](terms,packed).items()}
    assert exact == vertices[-1][0]
    word = [2*signs[0]]
    for pivot,exponent,i in zip(pivots,exponents,range(4)):
        word.extend(S['power']((1,) if pivot=='a' else (-2,1,2),exponent))
        word.append(2*signs[i+1])
    assert times(exact,{0:-1,1:-1}) == pairing(RED(tuple(word)),1)


def main():
    assert column(BUR(SUBST((2,),FOLD)),0) == ({},{},{1:1})
    identity = ((ONE,{},{}),({},ONE,{}),({},{},ONE))
    assert MUL(B,BI)==MUL(BI,B)==identity
    count = 0
    for signs,pivots,_ in signs_and_pivots(4,True):
        for exponents in [(-2,1,0,-1), (0,0,0,0), (1,2,1,2)]:
            check(signs,pivots,exponents)
            count += 1
    print(f'Checked {count} exact paths against the frame transfer, four-turn closure formula, mode expansion, and direct Laurent pairing.')


if __name__ == '__main__':
    main()
