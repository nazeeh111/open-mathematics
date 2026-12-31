"""Independently reproduce the finite path census with integer arithmetic.

Scale the surface by sqrt(D), store doubled spatial coordinates of centers,
and rotate the endpoints of a step through actual cuboid edges. No fine grid
is built. Doubling blocks of NN EE steps allows fast replay from every frame.
Run python3 -B path_check.py to compare against certificates/path-census.txt.
"""
from math import gcd
from pathlib import Path
from itertools import combinations_with_replacement


def require(ok, why):
    if not ok:
        raise ValueError(why)


def headings(face, high, p, q):
    """A quarter-turn orbit in an outward frame on the given face."""
    i, j = (face+1)%3, (face+2)%3
    ans = []
    for _ in range(4):
        v = [0,0,0]
        v[i], v[j] = p, q if high else -q
        ans.append(tuple(v))
        p,q = -q,p
    return ans


def travel(point, vector, face, size):
    # Extend to the tentative endpoint in the current plane. For each edge
    # crossed, the untraveled fraction is the overshoot divided by the
    # corresponding step component. Cross the earliest edge first.
    end = [x+2*t for x,t in zip(point,vector)]
    v = list(vector)
    for _ in range(5):
        first = None
        for i,t in enumerate(end):
            if 0<=t<=size[i]:
                continue
            sign = 1 if t>size[i] else -1
            extra = t-size[i] if sign==1 else -t
            speed = abs(v[i])
            require(0<extra<2*speed, "invalid crossing")
            if first is not None:
                _,_,dist,w = first
                require(extra*w!=dist*speed, "step through a vertex")
                if extra*w<dist*speed:
                    continue
            first = i,sign,extra,speed
        if first is None:
            require(sum(x in (0,b) for x,b in zip(end,size))==1, "center on an edge")
            return tuple(end),tuple(v),face
        i,sign,extra,speed = first
        inward = 1 if end[face]==0 else -1
        end[face] += inward*extra
        end[i] -= sign*extra
        v[face],v[i] = inward*speed,0
        face = i
    raise ValueError("step crossed too many faces")


def table(dims,p,q):
    a,b,c = dims
    D = p*p+q*q
    size = tuple(2*D*x for x in dims)
    first = (p-q,p+q,size[2])
    locs = [(first,2)]
    idx = {first:0}
    moves,colors = [],[]
    area = 2*D*(a*b+b*c+c*a)
    dirs = {(i,h):headings(i,h,p,q) for i in range(3) for h in (False,True)}
    for point,face in locs:
        require(len(locs)<=area, "too many centers")
        turns = dirs[face,point[face]>0]
        # SW is a grid vertex in the development of this face. Folding
        # across a box edge preserves the parity of the coordinate sum.
        twice = [x-u-v for x,u,v in zip(point,turns[0],turns[1])]
        require(all(t%2==0 for t in twice), "nonintegral vertex")
        colors.append((sum(twice)//2)%2)
        for v in turns:
            end,w,k = travel(point,v,face,size)
            if end not in idx:
                idx[end] = len(locs)
                locs.append((end,k))
            moves.append(4*idx[end]+dirs[k,end[k]>0].index(w))
    require(len(locs)==area, "wrong size of the center orbit")
    for t,z in enumerate(moves):
        require(moves[z^2]==(t^2), "transport reversal")
        require((colors[t//4]^colors[z//4]^(t&1)^(z&1))==1, "vertex parity")
    return moves,colors


def images(half,east,colors):
    sets = [set(),set()]
    starts = len(east)
    frames = range(starts)
    count = 0
    population = getattr(int,"bit_count",lambda mask:bin(mask).count("1"))
    squares = [1<<(t//4) for t in frames]
    for sign in (1,-1):
        # A north step is a rotated east step followed by undoing the turn.
        turn = [(t&~3)+((t+sign)%4) for t in frames]
        back = [(t&~3)+((t-sign)%4) for t in frames]
        north = [back[east[z]] for z in turn]
        prefix = [squares[t] | squares[north[t]] | squares[north[north[t]]]
                  for t in frames]
        third = [east[north[north[t]]] for t in frames]
        block = [prefix[t] | squares[third[t]] for t in frames]
        jump = [east[z] for z in third]
        # Prepend 2^j complete four-step blocks to a final NN as needed.
        require(half%4==3,"wrong path length")
        length = half//4
        while length:
            if length&1:
                prefix = [block[t] | prefix[jump[t]] for t in frames]
            length //= 2
            if length:
                block = [block[t] | block[jump[t]] for t in frames]
                jump = [jump[z] for z in jump]
        for t,mask in enumerate(prefix):
            if population(mask)==half:
                count += 1
                color = colors[t//4]^(t&1)^(sign<0)
                sets[color].add(mask)
    return count,sets


def census():
    rows = ["p q a b c length starts live same opposite"]
    ordinary = tilted = starts = possible = same_color = mixed = 0
    for p in range(1,21):
        for q in range(1-p,p):
            D = p*p+q*q
            if gcd(p,q)!=1 or D%2==0:
                continue
            triples = []
            for a,b,c in combinations_with_replacement(range(1,21),3):
                half = D*(a*b+b*c+c*a)
                if D*c*c<=400 and half%16==7 and half>=23:
                    triples.append((c,b,a,half))
            for c,b,a,n in sorted(triples):
                live,masks = images(n,*table((a,b,c),p,q))
                full = (1<<(2*n))-1
                same = sum((full^x) in group for group in masks for x in group)
                opposite = sum((full^x) in masks[1] for x in masks[0])
                rows.append(' '.join(map(str,[p,q,a,b,c,n,16*n,live,same,opposite])))
                ordinary += q==0
                tilted += q!=0
                starts += 16*n
                possible += live>0
                same_color += same>0
                mixed += opposite>0
    rows += [f"Grid {ordinary}, tilted {tilted}, seeds {starts}.",
             f"One path {possible}, equal colors {same_color}, opposite colors {mixed}."]
    return '\n'.join(rows)+'\n'


if __name__=="__main__":
    file = Path(__file__).parent/'certificates'/'path-census.txt'
    report = census()
    require(report==file.read_text(encoding='ascii'), "census differs")
    print(*report.splitlines()[-2:],sep='\n')
