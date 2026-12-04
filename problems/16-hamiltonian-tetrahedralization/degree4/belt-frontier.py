"""All lengths of prismatoid chains with triangular and quadrilateral rings."""
from collections import Counter, deque
from itertools import combinations


def rim_states(size):
    # First label is joined to the path start. Any other two are paired.
    triples = [(i, *sorted(set(group)-{i}))
               for group in combinations(range(size), 3) for i in group]
    return [(i,) for i in range(size)] + triples


def components_from(vertex, graph):
    reached = {vertex}
    queue = [vertex]
    for node in queue:
        for other in graph[node] - reached:
            reached.add(other)
            queue.append(other)
    return reached


def route(lower, upper, entering=None, apex=None):
    size = len(lower) + len(upper)
    nodes = set(range(size))
    if apex is not None:
        first, last = lower[apex-1], lower[apex]
        nodes = {v for v in nodes if (v-first) % size > (last-first) % size}
    inputs = set() if entering is None else {lower[i] for i in entering}
    edges = [(v, (v+1) % size) for v in sorted(nodes) if (v+1) % size in nodes]
    for mask in range(1 << len(edges)):
        graph = {v: set() for v in nodes}
        for i, (v,w) in enumerate(edges):
            if mask >> i & 1:
                graph[v].add(w)
                graph[w].add(v)
        needed = {v: 2-len(graph[v])-(v in inputs) for v in nodes}
        if min(needed.values()) < 0:
            continue
        for start in nodes if apex is not None else (None,):
            exits = set()
            for v in nodes:
                deficit = needed[v] - (v == start)
                if deficit == 1 and v in upper:
                    exits.add(v)
                elif deficit != 0:
                    break
            else:
                if len(exits) not in (1,3):
                    continue
                connected = {v: set(neighbors) for v,neighbors in graph.items()}
                root = start
                if entering is not None:
                    root = lower[entering[0]]
                    if len(entering) == 3:
                        a,b = (lower[i] for i in entering[1:])
                        connected[a].add(b)
                        connected[b].add(a)
                part = components_from(root, connected)
                terminal = part & exits
                if len(terminal) != 1:
                    continue
                single = upper.index(next(iter(terminal)))
                if len(exits) == 1:
                    if part == nodes:
                        yield (single,)
                else:
                    a,b = sorted(exits-terminal)
                    other_part = components_from(a, connected)
                    if b in other_part and part | other_part == nodes:
                        yield (single,*sorted([upper.index(a),upper.index(b)]))


def belt_words(m,n):
    for both_count in range(min(m,n)+1):
        positions = range(m+n-both_count)
        for both in combinations(positions,both_count):
            for low in combinations(sorted(set(positions)-set(both)),m-both_count):
                yield ''.join('B' if i in both else 'L' if i in low else 'U'
                              for i in positions)


def lists(word):
    return tuple(i for i,c in enumerate(word) if c=='L'), tuple(
        i for i,c in enumerate(word) if c=='U')


def simple_cycle(word):
    return sum(c=='L' and word[i-1]=='U' for i,c in enumerate(word)) >= 2


def first_states(word, m):
    result = set()
    for apex in range(m):
        index = 0
        triangles = ''
        for c in word:
            # At B, UL gives both triangles to the starting lower corner;
            # LU gives both to its successor. This preserves apex compatibility.
            triangles += ('UL' if index==apex else 'LU') if c=='B' else c
            index += c != 'U'
        if not simple_cycle(triangles):
            return None
        low,high = lists(triangles)
        result.update(route(low,high,apex=apex))
    return result


def census():
    transitions = {}
    found = set()
    for m in (3,4):
        for n in (3,4):
            matrices = set()
            states = rim_states(n)
            def encode(options):
                return sum(1 << states.index(s) for s in set(options))
            for word in belt_words(m,n):
                options = first_states(word,m)
                if options is not None:
                    found.add((n,encode(options)))
                if 'B' in word or not simple_cycle(word):
                    continue
                low, high = lists(word)
                for j in range(m):
                    rotated = low[j:]+low[:j]
                    matrices.add(tuple(encode(route(rotated,high,entering=s))
                                       for s in rim_states(m)))
            transitions[m,n] = matrices

    print('initial sets by width',dict(sorted(Counter(n for n,_ in found).items())))
    queue = deque(found)
    while queue:
        m, mask = queue.popleft()
        assert mask & ((1 << m)-1), ('no single exit',m,mask)
        for n in (3,4):
            for mapping in transitions[m,n]:
                reached = 0
                for i,options in enumerate(mapping):
                    if mask >> i & 1:
                        reached |= options
                if (n,reached) not in found:
                    found.add((n,reached))
                    queue.append((n,reached))
    print('closed sets by width',dict(sorted(Counter(n for n,_ in found).items())))
    print('transition counts', {key:len(value) for key,value in transitions.items()})


if __name__ == '__main__':
    census()
