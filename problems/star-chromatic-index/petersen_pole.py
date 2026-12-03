"""Count Petersen three-pole extensions with six named colors, by exact bit masks."""
from collections import Counter
from itertools import combinations, permutations, product
from math import perm
from pilot import named_constraints, accepts_constraints

# The rim goes around vertices representing the six pairs {0,i},{1,i} (i=2,3,4).
# The first three rows give the ports. At each port its two rim neighbors
# are opposite. Positions in the prescription are (external, first arm, second arm).
RIM = (1,5,3,4,2,6)
ARMS = ((3,6),(2,5),(1,4))
EDGES = [(7+i,u) for i,arms in enumerate(ARMS) for u in (10+i,*arms)]
EDGES += [(u,RIM[(i+1)%6]) for i,u in enumerate(RIM)]
INCIDENCES, WINDOWS = named_constraints(EDGES)
RIM_WORDS = [w for w in product(range(6),repeat=6)
             if all(w[i]!=w[(i+1)%6] and len({w[(i+j)%6] for j in range(4)})>=3
                    for i in range(6))]
ALL = (1<<len(RIM_WORDS))-1


def build_mask(test):
    buf = bytearray((len(RIM_WORDS)+7)//8)
    for i,w in enumerate(RIM_WORDS):
        if test(w):
            buf[i//8] |= 1<<(i%8)
    return int.from_bytes(buf,'little')


VALUES = [[build_mask(lambda w: w[i]==c) for c in range(6)] for i in range(6)]
EQUAL = {(i,j):build_mask(lambda w:w[i]==w[j]) for i,j in combinations(range(6),2)}
RAINBOW = build_mask(lambda w:len(set(w))==6)


def normalize(word):
    renaming = {}
    return tuple(renaming.setdefault(c,len(renaming)) for c in word)


def boundary_words():
    """One representative per global color renaming."""
    claws = list(permutations(range(6),3))
    return {normalize((0,1,2)+a+b) for a,b in product(claws,repeat=2)}


def solutions(word):
    def equal_mask(i,j):
        if i>j:
            i,j = j,i
        if j<9:
            return ALL if word[i]==word[j] else 0
        if i<9:
            return VALUES[j-9][word[i]]
        return EQUAL[i-9,j-9]
    mask = ALL
    for i,j in INCIDENCES:
        if i<9:
            mask &= ~equal_mask(i,j)
    for (a,c),(b,d) in WINDOWS:
        if min(a,b,c,d)<9:
            mask &= ~(equal_mask(a,c)&equal_mask(b,d))
    return mask


def flip(word,port):
    i = 3*port+1
    return word[:i]+(word[i+1],word[i])+word[i+2:]


def symmetry_class(word):
    claws = [word[i:i+3] for i in (0,3,6)]
    return min(normalize(tuple(x for p in order for x in (p[0],p[1+s],p[2-s])))
               for order in permutations(claws) for s in (0,1))


if __name__=='__main__':
    words = boundary_words()
    masks = {w:solutions(w) for w in words}
    hist, bad_orbits = Counter(),set()
    min_direct = min(mask.bit_count() for mask in masks.values() if mask)
    least_best = len(RIM_WORDS)
    no_rainbow = 0
    for w,mask in masks.items():
        neighbors = [masks[normalize(flip(w,i))] for i in range(3)]
        if not mask:
            bad_orbits.add(symmetry_class(w))
            hist[sum(bool(x) for x in neighbors)] += 1
        least_best = min(least_best,max(x.bit_count() for x in (mask,*neighbors)))
        no_rainbow += not any(x&RAINBOW for x in (mask,*neighbors))
    assert len(words)==2700 and hist=={2:6,3:12}
    assert sum(perm(6,len(set(w))) for w in words if not masks[w])==12960
    assert (min_direct,least_best)==(1,2)
    assert bad_orbits=={tuple(map(int,s)) for s in ('012012324','012023045','012102324')}
    # Independently check a returned edge-ID witness, including its boundary.
    w = normalize(flip(tuple(map(int,'012023045')),0))
    if not masks[w]:
        w = normalize(flip(tuple(map(int,'012023045')),1))
    mask = masks[w]
    assert mask and accepts_constraints((INCIDENCES,WINDOWS),w+RIM_WORDS[(mask&-mask).bit_length()-1])
    print('2700 prescriptions: 2682 directly extend, 18 require one swap')
    print('failing symmetry classes:',sorted(''.join(map(str,w)) for w in bad_orbits))
    print('minimum direct count among positive cases:',min_direct)
    print('minimum of best count with at most one swap:',least_best)
    print('prescriptions with no rainbow solution after at most one swap:',no_rainbow)
