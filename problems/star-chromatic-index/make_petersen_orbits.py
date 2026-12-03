"""Verify boundary symmetries and regenerate the Lean witness data between its markers."""
from itertools import combinations, permutations, product
from pathlib import Path

from pilot import accepts_constraints, named_constraints

PAIRS = list(combinations(range(5),2))
CORE = [(i,j) for i,j in combinations(range(1,10),2)
        if set(PAIRS[i]).isdisjoint(PAIRS[j])]
EDGES = CORE + [(7,10),(8,11),(9,12)]
CLAWS = [(12,8,11), (13,5,10), (14,2,9)]
RIM = [0,1,3,4,6,7]
INC, WINDOWS = named_constraints(EDGES)


def normalize(word):
    names = {}
    return tuple(names.setdefault(x,len(names)) for x in word)


def orbit(word):
    rows = [word[i:i+3] for i in range(0,9,3)]
    return {normalize(x for j in order for x in (rows[j][0],rows[j][1+flip],rows[j][2-flip]))
            for order in permutations(range(3)) for flip in (0,1)}


def check_symmetry():
    induced = set()
    for permutation in permutations(range(5)):
        images = [PAIRS.index(tuple(sorted(permutation[i] for i in pair))) for pair in PAIRS]
        if images[0] != 0:
            continue
        images += [images[v]+3 for v in (7,8,9)]
        edge_images = [EDGES.index(tuple(sorted((images[u],images[v])))) for u,v in EDGES]
        order = tuple(edge_images[e]-12 for e,_,_ in CLAWS)
        flip = int(edge_images[CLAWS[0][1]]==CLAWS[order[0]][2])
        for i,(s,a,b) in enumerate(CLAWS):
            row = CLAWS[order[i]]
            assert (edge_images[s],edge_images[a],edge_images[b])==(row[0],row[1+flip],row[2-flip])
        induced.add((order,flip))
    assert len(induced)==12


def witness(word):
    # Constraints become active immediately after their last free edge is assigned.
    levels = [set(RIM[:i])|{e for row in CLAWS for e in row} for i in range(7)]
    checks = [[] for _ in levels]
    for a,b in INC:
        checks[next(i for i,known in enumerate(levels) if {a,b}<=known)].append((a,b,a,b))
    for (a,c),(b,d) in WINDOWS:
        i = next(i for i,known in enumerate(levels) if {a,b,c,d}<=known)
        checks[i].append((a,c,b,d))
    for swap in (-1,0,1,2):
        colors = [0]*15
        for j,(s,a,b) in enumerate(CLAWS):
            w = word[3*j:3*j+3]
            colors[s],colors[a],colors[b] = (w[0],w[2],w[1]) if swap==j else w

        def visit(i):
            if any(colors[a]==colors[c] and colors[b]==colors[d] for a,c,b,d in checks[i]):
                return False
            if i==len(RIM):
                return True
            for colors[RIM[i]] in range(6):
                if visit(i+1):
                    return True
            return False

        if visit(0):
            assert accepts_constraints((INC,WINDOWS),colors)
            return colors.copy()
    raise ValueError(word)


def pack(word):
    return sum(c<<(3*i) for i,c in enumerate(word))


def main():
    check_symmetry()
    triples = list(permutations(range(6),3))
    normalized = {normalize((0,1,2)+x+y) for x,y in product(triples,repeat=2)}
    reps = {min(orbit(w)) for w in normalized}
    assert len(normalized)==2700 and len(reps)==273
    items = [(pack(w),pack(witness(w))) for w in sorted(reps)]
    rows = [', '.join(f'({a},{b})' for a,b in items[i:i+4]) for i in range(0,len(items),4)]
    table = '/- BEGIN WITNESSES -/\ndef witnesses : List (Nat × Nat) := [\n  '+',\n  '.join(rows)+'\n]\n/- END WITNESSES -/'
    path = Path(__file__).with_name('PetersenPole.lean')
    src = path.read_text()
    a,b = src.index('/- BEGIN WITNESSES -/'),src.index('/- END WITNESSES -/')+len('/- END WITNESSES -/')
    result = src[:a]+table+src[b:]
    if result!=src:
        path.write_text(result)
    print(len(reps),'representatives cover',len(normalized),'normalized ordered prescriptions')


if __name__=='__main__':
    main()
