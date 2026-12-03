"""Exact cube reset distances, with colors free to be renamed at the start."""
from collections import Counter
from itertools import combinations, permutations, product

from make_cube_cover_ports import EDGES, constraints
from pilot import accepts_constraints, named_constraints

SEED = (0,1,2,1,3,3,2,0,3,1,2,0)
COLORS = range(6)
PERMS = list(permutations(COLORS))
ALL = (1 << len(PERMS)) - 1
IMAGES = [[sum(1 << k for k,p in enumerate(PERMS) if p[c] == t)
           for t in COLORS] for c in COLORS]
CUBE = named_constraints(EDGES)


def normalize(word):
    labels = {}
    return tuple(labels.setdefault(c,len(labels)) for c in word)


def ordered_profiles():
    """Retain port order; disregard color names and order of a forbidden pair."""
    result = set()
    for p in ((0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)):
        for forbid in product(*(combinations(set(COLORS)-{c},2) for c in p)):
            result.add(min(normalize(tuple(x for i,pair in enumerate(order)
                                           for x in (p[i],*pair)))
                           for order in product(*(permutations(pair) for pair in forbid))))
    return result


def colorings():
    rules = [[] for _ in EDGES]
    incident, windows = CUBE
    for i,j in incident:
        rules[max(i,j)].append(((i,j),))
    for a,b in windows:
        rules[max(*a,*b)].append((a,b))

    def search(word, used):
        if len(word) == len(EDGES):
            yield word
            return
        for c in range(min(6,used+1)):
            z = word+(c,)
            if all(any(z[i]!=z[j] for i,j in r) for r in rules[len(word)]):
                yield from search(z,max(used,c+1))
    return set(search((),0))


def bfs(words):
    queue = [SEED]
    parents = {SEED:None}
    distance = {SEED:0}
    for w in queue:
        for i in range(len(w)):
            for c in COLORS:
                changed = w[:i]+(c,)+w[i+1:]
                z = normalize(changed)
                if z in words and z not in parents:
                    # Store the full renaming from this normalized child back
                    # to the actual color names of its parent's changed word.
                    used = tuple(dict.fromkeys(changed))
                    names = used+tuple(x for x in COLORS if x not in used)
                    parents[z] = (w,names)
                    distance[z] = distance[w]+1
                    queue.append(z)
    return queue,parents,distance


def projected_rules(word, rules):
    """Substitute the interior and retain only the variable boundary equalities."""
    result = set()
    for rule in rules:
        atoms = []
        for i,j in rule:
            i,j = sorted((i,j))
            if j < 12:
                if word[i] != word[j]:
                    break
            elif i >= 12:
                atoms.append((6+i-12,j-12))
            else:
                atoms.append((word[i],j-12))
        else:
            result.add(tuple(atoms))
    return result


def admissible_names(word, rules, profile):
    options = ALL
    for j in range(3):
        for e in (3+2*j,4+2*j):
            for t in profile[3*j:3*j+3]:
                options &= ~IMAGES[word[e]][t]
        if not options:
            return 0
    for rule in rules:
        bad = options
        for i,j in rule:
            # i>=6 means compare two prescribed terminal colors.
            if i>=6:
                if profile[(i-6)*3] != profile[j*3]:
                    bad = 0
                    break
            else:
                bad &= IMAGES[i][profile[j*3]]
        options ^= bad
        if not options:
            break
    return options


def actual_route(w, labels, parents):
    """Lift a quotient path backwards, starting from the chosen target labels."""
    route = []
    while True:
        route.append(tuple(labels[c] for c in w))
        if parents[w] is None:
            return route[::-1]
        w, names = parents[w]
        labels = tuple(labels[names.index(c)] for c in COLORS)


def renaming_distance():
    vertices = list(permutations(COLORS,4))
    queue = [(0,1,2,3)]
    distance = {queue[0]:0}
    for w in queue:
        for z in vertices:
            if z not in distance and all(a==b or b not in w for a,b in zip(w,z)):
                distance[z] = distance[w]+1
                queue.append(z)
    return Counter(distance.values())


def seed_vertex_symmetry():
    coordinates = (0,1,2,4,6,5,3,7)
    images = set()
    for translation in range(8):
        for axes in permutations(range(3)):
            def image(v):
                x = coordinates[v]
                z = sum(((x>>i)&1)<<axes[i] for i in range(3)) ^ translation
                return coordinates.index(z)
            word = [-1]*12
            for i,(u,v) in enumerate(EDGES):
                j = EDGES.index(tuple(sorted((image(u),image(v)))))
                word[j] = SEED[i]
            if normalize(word)==SEED:
                images.add(image(0))
    assert images==set(range(8))


def replay():
    seed_vertex_symmetry()
    queue,parents,distance = bfs(colorings())
    rules = [r for batch in constraints() for r in batch]
    terminal_rules = [r for r in rules if any(max(pair)>=12 for pair in r)]
    remaining = ordered_profiles()
    assert len(remaining)==391
    histogram = Counter()
    for w in queue:
        reduced = projected_rules(w,terminal_rules)
        for p in list(remaining):
            mask = admissible_names(w,reduced,p)
            if not mask:
                continue
            labels = PERMS[(mask & -mask).bit_length()-1]
            route = actual_route(w,labels,parents)
            assert normalize(route[0])==SEED and len(route)-1==distance[w]
            assert all(accepts_constraints(CUBE,z) for z in route)
            assert all(sum(a!=b for a,b in zip(x,y))==1 for x,y in zip(route,route[1:]))
            colors = route[-1]+p[::3]
            assert all(colors[i] not in p[3*j:3*j+3]
                       for j in range(3) for i in (3+2*j,4+2*j))
            assert all(any(colors[i]!=colors[j] for i,j in r) for r in rules)
            if p==(0,1,2)*3:
                assert distance[w]==4
            histogram[distance[w]] += 1
            remaining.remove(p)
        if not remaining:
            break
    assert not remaining and histogram=={0:196,1:152,2:31,3:7,4:5}
    relabel = renaming_distance()
    assert relabel=={0:1,1:20,2:150,3:189}
    print('Reset distances:',sorted(histogram.items()))
    print('Vacant-name round distances:',sorted(relabel.items()))


if __name__=='__main__':
    replay()
