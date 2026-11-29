"""Generate joining ribbons whose planar diagrams have at most two empty bigons."""
from itertools import combinations,product


def compositions(size, depth):
    for cuts in combinations(range(1,size),depth-1):
        positions = (0,*cuts,size)
        yield tuple(b-a for a,b in zip(positions,positions[1:]))


def sparse_matchings(size, maximum_peaks):
    """Generate noncrossing matchings with at most the given Dyck path peaks."""
    for depth in range(1, min(size, maximum_peaks)+1):
        splits=tuple(compositions(size,depth))
        for opens,closes in product(splits,repeat=2):
            height=0
            for opening,closing in zip(opens,closes):
                height+=opening-closing
                if height<0:
                    break
            else:
                stack, pairs, position = [], [], 0
                for opening,closing in zip(opens,closes):
                    stack.extend(range(position,position+opening))
                    position+=opening
                    for _ in range(closing):
                        pairs.append((stack.pop(),position))
                        position+=1
                yield pairs


def joining_orders(size):
    """Generate joined arcs whose ribbon diagram has at most two bigonal faces."""
    shared, endpoint = (-1,0), (-2,0)
    boundary = (shared,*((i,1) for i in range(size)),endpoint,*((i,-1) for i in reversed(range(size))))
    far_endpoint = boundary.index(endpoint)
    removals = [(i,tuple(j for j in range(len(boundary)) if j not in (i,far_endpoint)))
                for i in range(1,len(boundary)) if i!=far_endpoint]
    # Omitting the unmatched alpha token and the endpoint of gamma can
    # make at most two further chords join consecutive matched tokens.
    for pairs in sparse_matchings(size, 4):
        adjacent = [(i,j) for i,j in pairs if j==i+1]
        wraps = (0,2*size-1) in pairs
        # Consecutive matched endpoints can fail adjacency only on the two
        # sides of the omitted tokens. Ignore the cyclic closing pair until
        # this cheap test passes.
        for tip,positions in removals:
            short = 0
            for i,j in adjacent:
                if positions[j]==positions[i]+1:
                    short += 1
                    if short>2:
                        break
            else:
                if wraps and positions[-1]==len(boundary)-1:
                    short+=1
                if short>2:
                    continue
                opposite={a:b for i,j in pairs for a,b in ((positions[i],positions[j]),(positions[j],positions[i]))}
                swap=lambda i: len(boundary)-i
                position, visit,signs=0,[],[]
                while position!=tip:
                    arrival=opposite[position]
                    crossing, sign = boundary[arrival]
                    assert crossing>=0
                    visit.append(crossing)
                    signs.append(sign)
                    position=swap(arrival)
                if len(visit)==size:
                    yield tuple(visit.index(i) for i in range(size)),tuple(signs),short
