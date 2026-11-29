"""Check the exact Laurent self-adjoint obstructions at seven color occurrences."""

from fractions import Fraction
from itertools import combinations
from math import isqrt

from jet_arithmetic import Polynomial as P, reflecting_word, self_adjoint_jets, solve_linear


def variables(count):
    return tuple(P({(i,): 1}) for i in range(count))


def jets(pattern, parameters, depth=3):
    return self_adjoint_jets(reflecting_word(depth, tuple(map(int, pattern)), parameters))


def check_polynomial(actual, expected):
    assert not actual-expected, (str(actual),str(expected))


def first_solution(pattern):
    first = jets(pattern, variables(7), 1)
    assert not any(f for row in first[0] for f in row)
    assert all(len(term) <= 1 for row in first[1] for entry in row for term in entry.terms)
    return solve_linear((f for row in first[1] for f in row), 7)


def same_parameters(actual, expected):
    for f, g in zip(actual, expected):
        check_polynomial(f,g)


def necklace(bits):
    return min(bits[i:]+bits[:i] for i in range(len(bits)))


def verify_patterns():
    cases = set()
    for number in (4,6):
        for indices in combinations(range(7),number):
            pattern = ''.join('1' if i in indices else '0' for i in range(7))
            cases.add(min(necklace(pattern),necklace(pattern[::-1])))
    assert cases == {min(necklace(p),necklace(p[::-1])) for p in
                     ('0001111','0010111','0011011','0101011','1111110')}
    print("Verified every four- and six-odd pattern up to cyclic rotation and inversion.")


def verify_four_odd():
    a,b,c,d,e,f,g=variables(7)

    params=(-c-(e-f)*Fraction(1,10),-d-(e-f)*Fraction(1,2)+g,c,d,e,f,g)
    same_parameters(first_solution('0001111'),params)
    D=jets('0001111',params)
    check_polynomial(D[3][0][0],72*(e-f)*(Fraction(22,25)*(e-f)**2-1))
    D=jets('0001111',(-c,-d+g,c,d,f,f,g),2)
    check_polynomial(D[2][0][1],288*c*(d-g))

    params=(-c-5*d+e,-10*d-f+g,c,d,e,f,g)
    same_parameters(first_solution('0010111'),params)
    u,x,y,k,v=variables(5)
    D=jets('0010111',(-u-5*y,v-10*y,k+x+u,y,k+x,k,k+v))
    check_polynomial(D[3][1][1]-18*(u+7*y)*D[2][0][1],
                     144*y*(5+90*u*y+470*y**2-12*x*u-84*x*y))

    params=(-b-c+10*e+g,b,c,-5*e+f,e,f,g)
    same_parameters(first_solution('0011011'),params)
    D=jets('0011011',params)
    check_polynomial(D[3][0][0],720*e*(1-32*e**2))

    params=(-e,c+d-f+g,c,d,e,f,g)
    same_parameters(first_solution('0101011'),params)
    D=jets('0101011',params,2)
    check_polynomial(D[2][0][1],48*e*(-2*c+f-g))
    D=jets('0101011',(-e,d-c,c,d,e,g+2*c,g))
    check_polynomial(D[3][1][1],-5184*c*e**2)
    print("Verified all four-odd gap contradictions.")


def leading(p):
    return max(p.terms,key=lambda key:(len(key),key))


def row_remainder(poly, pivots):
    while poly and leading(poly) in pivots:
        index=leading(poly)
        poly=poly-poly.terms[index]*pivots[index]
    return poly


def in_monomial_span(goal, generators, x, y, search_degree):
    pivots={}
    for degree in range(search_degree + 1):
        for a in range(degree+1):
            monomial=x**a * y**(degree-a)
            for generator in generators:
                row=row_remainder(monomial*generator,pivots)
                if row:
                    index=leading(row)
                    pivots[index]=Fraction(1,row.terms[index])*row
        if not row_remainder(goal,pivots):
            print(f"Univariate certificate is in the rational linear span with multiplier degree {degree}.")
            return True
    return False


def divisors(n):
    return {x for d in range(1,isqrt(n)+1) if n%d==0 for x in (d,n//d)}


def verify_six_odd():
    a,b,c,d,e,f,g=variables(7)
    params=(c*Fraction(1,10)-d*Fraction(1,10)+f+g*Fraction(7,2),
            -c*Fraction(1,2)+d*Fraction(1,2)+e-g*Fraction(7,2),c,d,e,f,g)
    same_parameters(first_solution('1111110'),params)
    v,x,y,u,k=variables(5)
    def parameters(v,x,y,u,k):
        A,B,C=x+k,k,k-y
        return (C+v,B-5*v+14*u,A+10*v-35*u,A,B,C,u)
    D=jets('1111110',parameters(v,x,y,u,k),2)
    r=15*v**2+2*v*x-100*v*u-8*x*u+175*u**2
    check_polynomial(D[2][0][1],336*(3*u*y-r))
    V,X,U,K=variables(4)
    Y=Fraction(1,3)*(15*V**2+2*V*X-100*V-8*X+175)
    D=jets('1111110',tuple(U*m for m in parameters(V,X,Y,1,K)))
    assert not any(f for row in D[2] for f in row)
    polynomials=[]
    for i,j,coef in ((0,1,1),(0,2,2),(1,1,1),(1,2,2),(2,2,4)):
        difference=D[3][i][j]-coef*D[3][0][0]
        assert all(term.count(2)==3 and 3 not in term for term in difference.terms)
        polynomials.append(P({tuple(v for v in term if v != 2):c for term,c in difference.terms.items()}))
    coefficients=(77,-1321,8855,-28955,46018,-28238)
    candidate=P()
    for c in coefficients:
        candidate=candidate*V+c
    assert in_monomial_span(candidate,polynomials,V,X,2)
    for numerator in divisors(abs(coefficients[-1])):
        for denominator in divisors(coefficients[0]):
            for sign in (-1,1):
                x=Fraction(sign*numerator,denominator)
                value=0
                for c in coefficients:
                    value=value*x+c
                assert value!=0, x
    print("The exact quintic obstruction has no rational root.")


if __name__ == '__main__':
    verify_patterns()
    verify_four_odd()
    verify_six_odd()
