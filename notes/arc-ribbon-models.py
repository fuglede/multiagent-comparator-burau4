"""Build a rational polygonal representative of a joining-arc ribbon orbit."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

notes = Path(__file__).resolve().parent
ribbon = run_path(str(notes / 'arc-joining-two-crossings.py'))
transport = ribbon['cabled']
joining_orders = run_path(str(notes / 'arc-ribbon-matchings.py'))['joining_orders']
orientation, intersects, on_segment = (ribbon[name] for name in ('orientation','intersects','on_segment'))


def affine(x, y, fraction):
    return tuple(a+(b-a)*fraction for a,b in zip(x,y))


def boundary(order, signs):
    n = len(order)
    parameters = (None,*range(n+2,-1,-1))
    target_markers = [(-1,0),(-1,1),*((i,1) for i in range(1,n+1)),(n+2,1),(n+2,0)]
    half, target_half = [], []
    for i, (left,right) in enumerate(zip(parameters,parameters[1:])):
        middle = right+1 if left is None else Q(left+right,2)
        half.extend((left,middle))
        target_half.extend((target_markers[i],affine(*target_markers[i:i+2],Q(1,2))))
    half, target_half = half[1:], target_half[1:]
    circle = [(Q(1-k*k,1+k*k),Q(-2*k,1+k*k)) for k in half]
    source = [(-1,0),*circle,(1,0),*((x,-y) for x,y in circle[::-1])]
    target = [(-1,0),*target_half,(n+2,0),*((x,-y) for x,y in target_half[::-1])]
    target_index = {point:i for i,point in enumerate(target)}
    incoming = [source[target_index[order.index(i)+1, signs[i]]] for i in range(n)]
    outgoing = [source[target_index[order.index(i)+1,-signs[i]]] for i in range(n)]
    chords = list(zip([source[0],*outgoing[:-1]], incoming))
    for x,y in combinations(chords,2):
        assert not intersects(*x,*y)
    return source,target,chords,outgoing[-1]


def inside(point, polygon):
    return all(orientation(a,b,point)>0 for a,b in zip(polygon,polygon[1:]+polygon[:1]))


def safe_tail(chords, start):
    for exponent in range(3,35):
        end = affine(start,(0,0),Q(1,2**exponent))
        if all(not intersects(start,end,*edge) for edge in chords):
            return start,end
    raise ValueError('no simple tail')


def face_points(face, polygon, chords, tail):
    dart = next(d for d in face if d[0]=='A' and int(d[1:-1])<len(chords))
    index, side = int(dart[1:-1]), 1 if dart[-1]=='-' else -1
    a,b = chords[index]
    for offset in (Q(1,2),Q(1,3),Q(2,3),Q(1,4)):
        anchor = affine(a,b,offset)
        for exponent in range(3,35):
            delta=Q(side,2**exponent)
            point=(anchor[0]-delta*(b[1]-a[1]),anchor[1]+delta*(b[0]-a[0]))
            if not inside(point,polygon):
                continue
            if any(orientation(*edge,point)*orientation(*edge,anchor)<=0
                   for i,edge in enumerate(chords) if i!=index):
                continue
            if orientation(*tail, point)!=0:
                yield point


def subdivide_annulus(source,target,cap,edges,punctures):
    for exponent in range(2,40):
        inner = [affine(cap, v, Q(1,2**exponent)) for v in source]
        if any(inside(p,inner) for p in punctures):
            continue
        if all(orientation(*edge,c)*orientation(*edge,cap)>0 for edge in edges for c in inner):
            break
    else:
        raise ValueError('could not isolate the cap')
    center = (Q(min(x for x,_ in target)+max(x for x,_ in target),2),0)
    outer = [affine(center,q,3) for q in target]
    pieces = []
    for i in range(len(source)):
        j = (i+1)%len(source)
        corners = (source[i], source[j], inner[j], inner[i])
        mapped = (target[i], target[j], outer[j], outer[i])
        for choice in ((0,1,2),(0,2,3)):
            src = tuple(corners[k] for k in choice)
            dst = tuple(mapped[k] for k in choice)
            assert orientation(*src)*orientation(*dst)>0
            pieces.append((src,dst))
    return pieces


def barycentric(x, tri):
    a,b,c=tri
    area=orientation(a,b,c)
    return tuple(Q(orientation(*edge,x),area) for edge in ((b,c),(c,a),(a,b)))


def map_point(x, pieces):
    for src,dst in pieces:
        weights=barycentric(x,src)
        if min(weights)>=0:
            return tuple(sum(w*p for w,p in zip(weights,axis)) for axis in zip(*dst))
    raise ValueError('point outside annulus')


def map_segment(a,b,pieces):
    events={}
    for source,target in pieces:
        initial, final = barycentric(a,source), barycentric(b,source)
        lower,upper = Q(0),Q(1)
        for left,right in zip(initial,final):
            difference=right-left
            if difference>0:
                lower=max(lower,-left/difference)
            elif difference<0:
                upper=min(upper,-left/difference)
            elif left<0:
                break
        else:
            if lower<=upper:
                for parameter in (lower,upper):
                    if parameter not in events:
                        weights=affine(initial,final,parameter)
                        events[parameter]=tuple(sum(w*p for w,p in zip(weights,axis))
                                                for axis in zip(*target))
    assert min(events)==0 and max(events)==1
    return tuple(events[q] for q in sorted(events))


def polygonal_model(key):
    order, signs, fourth, exterior = key
    source,target,chords,tail_start = boundary(order,signs)
    _,faces = ribbon['face_cycles'](order,signs)
    tail = safe_tail(chords,tail_start)
    edges=(*chords,tail)
    cap = next(face_points(faces[exterior],source,chords,tail))
    for placed in face_points(faces[fourth],source,chords,tail):
        if placed!=cap:
            pieces=subdivide_annulus(source,target,cap,edges,(tail[1],placed))
            p4=map_point(placed,pieces)
            if p4[1]:
                break
    else:
        raise ValueError('could not place the fourth puncture')
    arc = [(0,0)]
    for edge in edges:
        arc.extend(map_segment(*edge,pieces))
    return tuple(arc),p4


def motion_outside(start,end,obstacle,stationary):
    sign = 1 if end[1]>=0 else -1
    height=sign*(2+max(abs(p[1]) for p in (start,end,*stationary)))
    for scale in range(1,30):
        for direction in (1,-1):
            x = end[0]+Q(direction,2**scale)
            path = (start,(start[0],height),(x,height),(x,end[1]),end)
            segments = tuple(zip(path,path[1:]))
            if all(not intersects(*segment,*obstacle) and
                   all(orientation(*segment,p)!=0 or not on_segment(*segment,p) for p in stationary)
                   for segment in segments):
                return path
    raise ValueError('no path avoiding the joining arc')


def support_motion(arc, p4, n):
    p1,p2,p3,p4_standard=(-2,0),(0,0),(n+1,0),(n+3,0)
    stationary = p1,p2,p3
    lift = motion_outside(p4_standard,p4,(p1,p3),stationary)
    reset = motion_outside(p1,arc[-1],(p2,p3),(p2,p3,p4))[::-1]
    lower = motion_outside(p4_standard,p4,(p2,p3),stationary)[::-1]
    return (*stationary,p4_standard), ((3,lift),(0,(p1,*arc[1:])),(0,reset),(3,lower))


def projection_epsilon(initial,motions):
    points=list(initial)
    excluded=set()
    for label,path in motions:
        assert points[label]==path[0]
        stationary=[p for i,p in enumerate(points) if i!=label]
        for a,b in (*combinations(stationary,2),*product(path,stationary)):
            assert a!=b
            if a[1]!=b[1]:
                excluded.add(Q(b[0]-a[0],a[1]-b[1]))
        points[label]=path[-1]
    assert tuple(points)==initial
    return next(Q(1,n) for n in range(100,200+len(excluded)) if Q(1,n) not in excluded)


def points_to_braid(initial,motions):
    eps=projection_epsilon(initial,motions)
    project=lambda p:p[0]+eps*p[1]
    points=list(initial)
    order=list(range(len(points)))
    crossings=[]
    for label,path in motions:
        stationary=[i for i in order if i!=label]
        for a,b in zip(path,path[1:]):
            assert not any(orientation(a,b,points[i])==0 and on_segment(a,b,points[i]) for i in stationary)
            start,end=project(a),project(b)
            between=(i for i in stationary if min(start,end)<project(points[i])<max(start,end))
            for i in sorted(between,key=lambda i:project(points[i]),reverse=start>end):
                q = (project(points[i])-start)/(end-start)
                height=affine(a,b,q)[1]-points[i][1]
                assert height
                j,k=sorted((order.index(label),order.index(i)))
                assert k==j+1
                crossings.append(-(j+1) if (end-start)*height>0 else j+1)
                order[j],order[k]=order[k],order[j]
        points[label]=path[-1]
    assert tuple(points)==initial and order==list(range(len(points)))
    return transport['reduce_word'](reversed(crossings))


def example(key):
    arc,fourth=polygonal_model(key)
    initial,motion=support_motion(arc,fourth,len(key[0]))
    return points_to_braid(initial,motion)


def fast_ribbons(size):
    add, mul, neg, one, t = (ribbon[name] for name in ('add', 'mul', 'neg', 'one', 't'))
    for order,signs,expected_bigons in joining_orders(size):
        edges,faces=ribbon['face_cycles'](order,signs)
        assert len(faces)==size+1
        bigons={i for i,face in enumerate(faces) if len(face)==2}
        assert len(bigons)==expected_bigons
        for exterior in range(len(faces)):
            required = bigons - {exterior}
            if len(required) > 1:
                continue
            for fourth in required or range(len(faces)):
                degrees=ribbon['crossing_degrees'](edges,faces,order,fourth,exterior)
                terms = add(*({degree: sign} for degree, sign in zip(degrees, signs)))
                yield (order, signs, fourth, exterior), add(one, mul(add(one, neg(t)), terms))

def check_pairings(size):
    counts = Counter()
    ribbons = tuple(fast_ribbons(size))
    if size <= 6:
        baseline = dict(ribbon['ribbons'](size))
        assert len(ribbons) == len(baseline) and dict(ribbons) == baseline
    for key, k in ribbons:
        counts['ribbons']+=1
        slope_ok = abs(ribbon['minus_one'](k))==1
        if not slope_ok:
            counts['capped slope exclusions']+=1
        trials = list(transport['candidate_axes']((k,{},{}))) if slope_ok else []
        if slope_ok and not trials:
            counts['norm or residue exclusions']+=1
        if size>3 and not trials:
            continue
        word=example(key)
        reference=tuple(row[0] for row in transport['burau'](word))
        a,b,c=reference
        middle=transport['add'](a,transport['neg'](transport['mul'](transport['add'](transport['one'],transport['u']),b)),transport['mul'](transport['u'],c))
        assert ribbon['normalized'](k)==ribbon['normalized'](middle),(key,k,word,middle)
        counts['model']+=1
        targets=tuple(transport['candidate_axes'](reference))
        assert len(targets)==len(trials)
        for target in targets:
            counts['candidate axes']+=1
            for solution in transport['transports'](reference,target,word,counts):
                counts['exact transports']+=1
                first=transport['carried_twist'](transport['reduce_word'](solution+word))
                transport['check_kernel'](transport['reduce_word'](first+(3,)+transport['inverse'](first)+(-3,)))
        if counts['model'] % 64 == 0:
            print(size, dict(counts), flush=True)
    print('finished', size, dict(counts), flush=True)

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('minimum', type=int)
    parser.add_argument('maximum', type=int)
    args = parser.parse_args()
    if not 1 <= args.minimum <= args.maximum:
        parser.error('Require 1 <= MINIMUM <= MAXIMUM.')
    for size in range(args.minimum, args.maximum+1):
        check_pairings(size)


if __name__ == '__main__':
    main()
