"""Recursive boundary obstruction to a local pendant extension on subcubic trees."""
from itertools import permutations, product

from pilot import named_constraints, accepts_constraints

# (cap color, sorted supported colors, alternating lengths beyond the cap).
A = ((0, (1, 2), (1, 2)),)
B = ((0, (1, 2), (2, 2)), (3, (1, 2), (1, 1)))
RULES = {
    A: (((1,(4,5),(2,2)), (3,(4,5),(1,1))), ((2,(0,3),(1,2)),)),
    B: (((1,(0,4),(1,2)),), ((2,(0,5),(1,2)),)),
}
ROOT = (((0,(2,3),(2,2)), (4,(2,3),(1,1))),
        ((1,(4,5),(2,2)), (2,(4,5),(1,1))))


def arm(state, b):
    a, supported, lengths = state
    return lengths[supported.index(b)] if b in supported else 0


def compatible(s, t):
    a,b = s[0],t[0]
    return a != b and arm(s,b) + arm(t,a) <= 1


def merge(left, right):
    result = set()
    for s,t in product(left,right):
        if not compatible(s,t):
            continue
        a,b = s[0],t[0]
        for c in set(range(6))-{a,b}:
            k,l = arm(s,c),arm(t,c)
            if max(k,l) <= 1:
                result.add((c,tuple(sorted((a,b))), (1+k,1+l) if a<b else (1+l,1+k)))
    return result


def relabel(state, perm):
    c,(a,b),lengths = state
    return perm[c],tuple(sorted((perm[a],perm[b]))),lengths if perm[a]<perm[b] else lengths[::-1]


def children(family):
    for basic,rule in RULES.items():
        if len(basic)!=len(family):
            continue
        for perm in permutations(range(6)):
            if tuple(relabel(s,perm) for s in basic)==family:
                return tuple(tuple(relabel(s,perm) for s in child) for child in rule)
    raise ValueError('unknown family')


def build(depth):
    """Freeze all old edges at root distance > depth (root-incident edges at 1)."""
    edges, colors, free = [], [], []
    def attach(parent, color, movable=False):
        child = len(edges)+1
        if movable:
            free.append(len(edges))
        edges.append((parent,child))
        colors.append(color)
        return child

    def branch(parent,family,r):
        cap, support, lengths = family[0]
        child = attach(parent,cap,r>0)
        if r:
            for descendant in children(family):
                branch(child,descendant,r-1)
        else:
            for b,k in zip(support,lengths):
                tip = attach(child,b)
                if k==2:
                    attach(tip,cap)
    for family in ROOT:
        branch(0,family,depth)
    return edges,colors,free


def replay():
    for basic, (left,right) in RULES.items():
        assert merge(left,right)==set(basic)
        assert basic[0] in merge(left[:1],right[:1])
    assert compatible(ROOT[0][0],ROOT[1][0]) and not merge(*ROOT)
    for depth in range(5):
        edges,colors,free = build(depth)
        assert accepts_constraints(named_constraints(edges),colors)
        if depth<=1:
            augmented = edges+[(0,len(edges)+1)]
            tests = named_constraints(augmented)
            for choices in product(range(6),repeat=len(free)+1):
                trial = colors+[choices[-1]]
                for i,c in zip(free,choices):
                    trial[i]=c
                assert not accepts_constraints(tests,trial)
        print(f'depth {depth}: {len(edges)} old edges, {len(free)} editable')
    print('Both recursive inclusions preserve their baseline. All root pairs reject a pendant.')


if __name__=='__main__':
    replay()
