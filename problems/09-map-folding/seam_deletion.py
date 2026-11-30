"""Build the obstruction for each non-uniform, non-alternating upper seam."""
from itertools import product
import argparse

from closure import maekawa, problem
from strip_join import hinges


def obstruction(seam):
    """Return the complete labels and a directed cycle of the embedded seed."""
    if not seam or set(seam) - {'0','1'}:
        raise ValueError('expected a nonempty binary upper seam')
    n = len(seam)
    start = next((i for i in range(n-2) if (seam[i]==seam[i+1]) !=
                  (seam[i+1]==seam[i+2])), None)
    if start is None:
        raise ValueError('the seam is uniform or alternating')
    sub = seam[start:start+3]
    reversed_cols = sub[0] != sub[1]
    flip = int(sub[-1] if reversed_cols else sub[0])
    seed = '100010100001'
    def shift(v):
        r,c = divmod(v,3)
        return r*n+start+(2-c if reversed_cols else c)
    bits = {}
    for (a,b,_), val in zip(hinges(3,3), seed):
        bits[tuple(sorted((shift(a),shift(b))))] = int(val)^flip

    # Determine the unique E/W type of the seed's upper seam change.
    j = start if reversed_cols else start+1
    east = bits[n+j,n+j+1] == int(seam[j])

    extensions = []
    def extend(old, new):
        extensions.append((old,new))
        left = min(old,new)
        # At a switching vertex E means majority = west label; W means its opposite.
        middle_rib = int(seam[left]) if east else 1-int(seam[left])
        lower_seam = 1-bits[n+old,2*n+old]
        bits[new,n+new] = int(seam[new])
        bits[n+new,2*n+new] = lower_seam
        bits[n+left,n+left+1] = bits[2*n+left,2*n+left+1] = middle_rib
        bits[left,left+1] = 1 ^ int(seam[old]) ^ int(seam[new]) ^ middle_rib

    for c in range(start-1,-1,-1):
        extend(c+1,c)
    for c in range(start+3,n):
        extend(c-1,c)
    labels=''.join(str(bits[a,b]) for a,b,_ in hinges(3,n))
    assert maekawa(n,labels)
    cycle=[shift(x) for x in (0,3,6,7,8,5,2,1,0)]
    # A global change of reference can reverse every arrow of the embedded seed.
    arcs,_ = problem(n,labels)
    directed = {(a,b) for a,b,_ in arcs}
    if (cycle[0],cycle[1]) not in directed:
        cycle.reverse()
    assert all((a,b) in directed for a,b in zip(cycle,cycle[1:]))
    for c in range(n-1):
        if seam[c]!=seam[c+1]:
            assert (bits[n+c,n+c+1]==int(seam[c]))==east
    # Reconstruct a lower-strip witness independently of the cycle.
    lower = [shift(x) for x in (4,3,6,7,8,5)]
    base = set(lower)
    if any(lower.index(a) >= lower.index(b) for a,b,_ in arcs if a in base and b in base):
        lower.reverse()
    for old,new in extensions:
        expanded = []
        for v in lower:
            if v % n != old:
                expanded.append(v)
            else:
                w = v-old+new
                expanded.extend((v,w) if (v,w) in directed else (w,v))
        lower = expanded
    assert sorted(lower)==list(range(n,3*n))
    rank = {v:i for i,v in enumerate(lower)}
    retained = [(a,b,s) for a,b,s in arcs if a>=n and b>=n]
    assert all(rank[a] < rank[b] for a,b,_ in retained)
    for i,(a,b,s) in enumerate(retained):
        for c,d,t in retained[:i]:
            if s==t:
                assert not (rank[a]<rank[c]<rank[b]<rank[d] or rank[c]<rank[a]<rank[d]<rank[b])
    return labels,cycle


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('seam',nargs='?')
    p.add_argument('--check-through',type=int)
    args=p.parse_args()
    if args.seam:
        labels,cycle=obstruction(args.seam)
        print('labels:',labels)
        print('strict cycle:',cycle)
    if args.check_through:
        for n in range(3,args.check_through+1):
            count=0
            for s in product('01',repeat=n):
                if all(x==y for x,y in zip(s,s[1:])) or all(x!=y for x,y in zip(s,s[1:])):
                    continue
                obstruction(''.join(s));count+=1
            print(f'{n} columns: {count} obstructed seam spellings')
