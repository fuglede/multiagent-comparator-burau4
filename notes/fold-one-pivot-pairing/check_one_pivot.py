"""Replay the Laurent identities and all six finite slope certificates."""

from five_edge_powers import B, BI, DOT, MUL, ONE, S, UNIT

ADD = S['polynomial_add']
ZERO = {}


def times(x,y):
    return DOT((x,),(y,))


def neg(x):
    return {k:-c for k,c in x.items()}


def conjugate(x):
    return {-k:c for k,c in x.items()}


def power_of_minus_u(k):
    return {k:(-1)**(k%2)}


def norm(x):
    return times(x,conjugate(x))


def valuation(x):
    return min(x) if x else float('inf')


def column(matrix,i):
    return tuple(row[i] for row in matrix)


def to_u(matrix):
    return tuple(tuple(conjugate(entry) for entry in row) for row in matrix)


s = {-1:1,1:1}
p = {-1:1,0:-1,1:1}
q = {-1:-1,0:1}
s_barq = times(s,{0:1,1:-1})
reflection = ((ONE,ZERO,ZERO),(ZERO,p,s_barq),(ZERO,q,neg(p)))
A = ((power_of_minus_u(1),ZERO,ZERO),(ZERO,power_of_minus_u(-1),ZERO),(ZERO,ZERO,ONE))
C_inverse = MUL(MUL(to_u(BI),((power_of_minus_u(-1),ZERO,ZERO),(ZERO,power_of_minus_u(1),ZERO),(ZERO,ZERO,ONE))),to_u(B))


def apply_plane_reflection(vector):
    d,n = vector
    return ADD(times(p,d),times(s_barq,n)), ADD(times(q,d),times(p,n),-1)


def action(vector, word):
    d,n = vector
    for generator, exponent in word:
        if generator=='a':
            n = times(power_of_minus_u(exponent),n)
        else:
            d,n = apply_plane_reflection((d,n))
            d,n = apply_plane_reflection((times(power_of_minus_u(exponent),d),n))
    return d,n


def projections(vector):
    d,n = vector
    return d,n,ADD(times(p,n),times(q,d),-1),ADD(times(s_barq,n),times(p,d))


def from_cross_ratio(numerator,denominator):
    return times(s,ADD(denominator,numerator,-1)),neg(ADD(times(s,denominator),numerator))


def check_reflection_and_eigenlines():
    identity = ((ONE,ZERO,ZERO),(ZERO,ONE,ZERO),(ZERO,ZERO,ONE))
    assert MUL(reflection,reflection)==identity
    assert MUL(MUL(reflection,to_u(B)),reflection)==to_u(BI)
    assert MUL(MUL(reflection,A),reflection)==C_inverse
    # The coordinates of the two C lines are (d,n) with slope n/d.
    first_d = {0:1,1:-1,2:1}
    second_d = ADD(first_d,{3:-1})
    for vector,eigenvalue in (
        ((ZERO,first_d,{0:-1,1:1}),power_of_minus_u(-1)),
        ((ZERO,second_d,neg(first_d)),ONE),
    ):
        assert tuple(DOT(row,vector) for row in C_inverse)==tuple(
            times(eigenvalue,entry) for entry in vector)
    # On the plane AE has eigenlines with slopes -1 and 1/s.
    for vector,eigenvalue in (((ONE,{0:-1}),power_of_minus_u(1)),((s,ONE),{-2:-1})):
        d,n=apply_plane_reflection(vector)
        assert (times(power_of_minus_u(-1),d),n)==tuple(times(eigenvalue,x) for x in vector)


def check_minus_one_specialization():
    def evaluate(matrix):
        return tuple(tuple(sum(c*(-1)**(k%2) for k,c in entry.items())
                           for entry in row) for row in matrix)

    stable = evaluate(to_u(B))
    identity = tuple(tuple(int(i==j) for j in range(3)) for i in range(3))
    nilpotent = tuple(tuple(a-b for a,b in zip(row,unit)) for row,unit in zip(stable,identity))
    square = tuple(tuple(sum(a*b for a,b in zip(row,column)) for column in zip(*nilpotent))
                   for row in nilpotent)
    assert all(not sum(a*b for a,b in zip(row,column))
               for row in square for column in zip(*nilpotent))
    assert nilpotent[0][0]==-1 and square[0][0]==-2
    assert evaluate(A)==evaluate(C_inverse)==identity


def check_radial_identities():
    upper = 25
    vectors = [UNIT]
    for _ in range(upper):
        vectors.append(tuple(DOT(row,vectors[-1]) for row in to_u(B)))
    for m,(x,y,z_coord) in enumerate(vectors):
        assert times(ADD(s,{0:2}),x)==ADD(s,ADD(power_of_minus_u(m),power_of_minus_u(-m)))
        if m>=1:
            assert y == conjugate(y)
            delta_d = neg(times(s,conjugate(z_coord)))
            delta_n = conjugate(y)
            assert not ADD(times(conjugate(y),delta_d),times(s,times(conjugate(z_coord),delta_n)))
            assert ADD(times(y,delta_n),times(z_coord,delta_d),-1)==ADD(ONE,norm(x),-1)
        if m==3:
            assert ADD(ONE,x)==ADD(ADD(ONE,{k:2*c for k,c in s.items()}),times(s,s),-1)
            assert y==p
            assert ADD(ADD(ONE,x),times(y,y))=={0:2}
        if m>=3:
            k=power_of_minus_u(m-2)
            assert times(times({1:1},z_coord),ADD(ONE,k,-1))==times(y,ADD(ONE,times({1:1},k)))
        if 1<=m<upper:
            radial = ADD(ADD(ONE,norm(x),-1),norm(vectors[m+1][0]),-1)
            geometric = {k:(-1)**(k%2) for k in range(m)}
            next_geometric = ADD(geometric,power_of_minus_u(m))
            assert radial==times(s,norm(times(geometric,next_geometric)))
    print(f'Checked the reflection, fixed slopes, radial coefficients through {upper}, Cramer numerators, and determinant norm identities.')


def check_valuation_certificates():
    steps = ((('a',3),),(),(),(('c',-1),),(('c',-1),),(('c',-1),('a',-2)))
    for j,word in enumerate(steps):
        num = times(power_of_minus_u(j),{0:1,1:1,2:1,3:1})
        den = {0:1,1:1,2:1}
        base = projections(action(from_cross_ratio(num,den),word))
        perturbation = projections(action((s,neg(s)),word))
        orders = tuple(map(valuation,base))
        bounds = tuple(a-valuation(b) if b else None for a,b in zip(orders,perturbation))
        necessary = max(b for b in bounds if b is not None)
        minimum_m = 8 if j==0 else j+2
        assert all(value!=float('inf') for value in orders)
        assert orders[0]==orders[1] and orders[2]==orders[3]
        assert minimum_m+1>necessary
        print(j,word,orders,bounds,minimum_m)


if __name__ == '__main__':
    check_reflection_and_eigenlines()
    check_minus_one_specialization()
    check_radial_identities()
    check_valuation_certificates()
