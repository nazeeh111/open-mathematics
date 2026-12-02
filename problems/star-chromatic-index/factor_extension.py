"""Project star constraints onto a matching after its complementary cycles are fixed."""
from collections import Counter, deque
from itertools import combinations, product
from pilot import accepts_constraints, direct_accepts, named_constraints


def project(constraints, fixed, size):
    """Unary bans, matching disequalities and ordered bans; local matching indices."""
    n = len(fixed)
    bans = [set() for _ in range(size)]
    unequal = set()
    ordered = set()
    incident, windows = constraints
    for a,b in incident:
        if b < n:
            assert fixed[a] != fixed[b]
        else:
            assert a < n  # remaining edges are a matching
            bans[b-n].add(fixed[a])
    for pairs in windows:
        if any(b < n and fixed[a] != fixed[b] for a,b in pairs):
            continue
        pending = [(a,b) for a,b in pairs if b >= n]
        if len(pending) == 1:
            a,b = pending[0]
            if a >= n:
                unequal.add((a-n,b-n))
            else:
                bans[b-n].add(fixed[a])
        else:
            assert len(pending) == 2, 'invalid factor coloring'
            (a,b),(c,d) = pending
            assert a < n and c < n and b != d
            ordered.add((b-n,d-n,fixed[a],fixed[c]))
    return bans, unequal, ordered


def extend(residual, palette_size):
    bans, unequal, ordered = residual
    choices = [sorted(set(range(palette_size))-bad) for bad in bans]
    for word in product(*choices):
        if all(word[a]!=word[b] for a,b in unequal) and all(
            (word[a],word[b])!=(x,y) for a,b,x,y in ordered):
            return word
    return None


three_edges = [(0,2),(1,4),(0,6),(1,8),(3,5),(2,7),(3,9),(4,6),(5,8),(7,9)]
three_word = (0,0,1,1,0,1,1,2,2,2)
three_matching = [(2*i,2*i+1) for i in range(5)]

petersen = [(i,(i+1)%5) for i in range(5)] + [(i+5,(i+2)%5+5) for i in range(5)]
spokes = [(i,i+5) for i in range(5)]
four_word = (0,1,0,2,3,0,0,1,2,3)


def sharp(factor, matching, word, k, global_witness):
    assert direct_accepts(factor, word)
    edges = factor + matching
    residual = project(named_constraints(edges), word, len(matching))
    bans, unequal, _ = residual
    assert all(bad == set(range(k)) for bad in bans)
    assert unequal == set(combinations(range(5),2))
    assert direct_accepts(edges, word+tuple(range(k,k+5)))
    assert direct_accepts(edges, global_witness)
    print(f'Fixed {k}-color factor needs {k+5} total; global witness uses {len(set(global_witness))}.')


def petersen_counts():
    outer = [w for w in product(range(4), repeat=5)
             if list(dict.fromkeys(w)) == list(range(4)) and direct_accepts(petersen[:5],w)]
    inner = [w for w in product(range(4), repeat=5) if direct_accepts(petersen[5:],w)]
    constraints = named_constraints(petersen+spokes)
    probe = (0,1,0,2,3,0,0,2,1,3)
    trial = (4,2,3,4,1)
    bans, unequal, ordered = project(constraints,probe,5)
    assert all(c not in bad for c,bad in zip(trial,bans))
    assert all(trial[a] != trial[b] for a,b in unequal)
    assert any((trial[a],trial[b]) == (x,y) for a,b,x,y in ordered)
    assert not direct_accepts(petersen+spokes,probe+trial)
    totals = [0,0]
    goals = set()
    for left,right in product(outer,inner):
        word = left+right
        problem = project(constraints,word,5)
        for i,k in enumerate((5,6)):
            witness = extend(problem,k)
            if witness is not None:
                assert accepts_constraints(constraints, word+witness)
                totals[i] += 1
                if k == 6:
                    goals.add(word)
    assert (len(outer)*len(inner),totals) == (600,[20,230])
    print('Petersen: 20/600 extend with five colors; 230/600 with six.')

    # Lift the 230 normalized targets to every labeled pair of cycle words.
    labeled_outer = [w for w in product(range(4), repeat=5) if direct_accepts(petersen[:5],w)]
    states = {a+b for a,b in product(labeled_outer, inner)}
    distance = {}
    for word in states:
        names = list(dict.fromkeys(word))
        normalized = tuple(names.index(c) for c in word)
        if normalized in goals:
            distance[word] = 0
    queue = deque(distance)
    while queue:
        word = queue.popleft()
        for i in range(10):
            for c in range(4):
                new = word[:i]+(c,)+word[i+1:]
                if new in states and new not in distance:
                    distance[new] = distance[word]+1
                    queue.append(new)
    assert Counter(distance.values()) == {0:5520, 1:3840, 2:4080, 3:960}
    assert distance.keys() == states and distance[four_word] == 2
    first = (0,1,3,2,3)+four_word[5:]
    repaired = (0,1,3,2,1)+four_word[5:]
    assert first in states and repaired in states
    assert direct_accepts(petersen+spokes, repaired+(3,4,5,5,4))
    print('All 14,400 labeled pairs reach a six-color extension within three single-edge moves.')


def periodic_check():
    labels = 'ABCDACYXYDBX'
    matching = [(labels.index(s),labels.rindex(s)) for s in 'ABCDYX']
    cycle = [(i,(i+1)%12) for i in range(12)]
    word = tuple(i%3 for i in range(12))
    residual = project(named_constraints(cycle+matching),word,6)
    assert all(bad == {0,1,2} for bad in residual[0])
    assert set(combinations(range(4),2)) <= residual[1]
    assert extend(residual,6) is None
    seven = extend(residual,7)
    assert seven is not None and direct_accepts(cycle+matching, word+seven)
    five = tuple(int(c)-1 for c in '121323412453435552')
    assert direct_accepts(cycle+matching,five)
    print('Periodic Hamiltonian cycle needs seven; verified unrestricted five-color witness.')


if __name__ == '__main__':
    sharp(three_edges,three_matching,three_word,3,
          (0,0,1,1,0,1,1,2,3,4,4,2,5,3,5))
    sharp(petersen,spokes,four_word,4,
          (0,1,0,2,3,2,3,0,1,1,4,2,3,4,4))
    petersen_counts()
    periodic_check()
