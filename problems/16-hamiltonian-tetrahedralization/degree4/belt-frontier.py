"""Boundary path states for arbitrary end facets and 3/4-sided interior rims."""
from collections import Counter, deque
from itertools import combinations, product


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


def route(lower, upper, entering):
    size = len(lower) + len(upper)
    nodes = set(range(size))
    inputs = {lower[i] for i in entering}
    for mask in range(1 << size):
        graph = {v: set() for v in nodes}
        for v in range(size):
            if mask >> v & 1:
                w = (v+1) % size
                graph[v].add(w)
                graph[w].add(v)
        exits = set()
        for v in nodes:
            needed = 2 - len(graph[v]) - (v in inputs)
            if needed == 1 and v in upper:
                exits.add(v)
            elif needed:
                break
        else:
            if len(exits) not in (1,3):
                continue
            # Contract the already covered part. For connectivity, parallel
            # edges can be merged here because degrees were checked above.
            root = lower[entering[0]]
            if len(entering) == 3:
                a,b = (lower[i] for i in entering[1:])
                graph[a].add(b)
                graph[b].add(a)
            part = components_from(root, graph)
            terminal = part & exits
            if len(terminal) != 1:
                continue
            single = upper.index(next(iter(terminal)))
            if len(exits) == 1:
                if part == nodes:
                    yield (single,)
            else:
                a,b = sorted(exits-terminal)
                other_part = components_from(a, graph)
                if b in other_part and part | other_part == nodes:
                    yield (single,*sorted([upper.index(a),upper.index(b)]))


def lists(word):
    return tuple(i for i,c in enumerate(word) if c=='L'), tuple(
        i for i,c in enumerate(word) if c=='U')


def simple_cycle(word):
    return sum(c=='L' and word[i-1]=='U' for i,c in enumerate(word)) >= 2


def first_routes(low,high,apex):
    size = len(low)+len(high)
    first = low[apex-1]
    last = low[apex]
    path = [(last+j)%size for j in range(1,(first-last)%size)]
    for end in (path[0],path[-1]):
        if end in high:
            yield (high.index(end),)
    # Three exits require exactly two components, hence one cut.
    for cut in range(1,len(path)):
        left, right = path[:cut],path[cut:]
        for a,b in [(left,right),(right,left)]:
            if len(b)<2 or b[0] not in high or b[-1] not in high:
                continue
            pair = sorted((high.index(b[0]),high.index(b[-1])))
            for end in (a[0],a[-1]):
                if end in high:
                    yield (high.index(end),*pair)


def arbitrary_first_words(n):
    for types in product('UB',repeat=n):
        for lengths in product(range(4),repeat=n):
            word = ''.join(t + 'L'*k for t,k in zip(types,lengths))
            m = sum(c != 'U' for c in word)
            if m >= 3:
                yield word, m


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
        result.update(first_routes(low,high,apex))
    return result


def census():
    transitions = {}
    found = set()
    for n in (3,4):
        for word,m in arbitrary_first_words(n):
            options=first_states(word,m)
            if options is not None:
                sts=rim_states(n)
                found.add((n,sum(1<<sts.index(s) for s in options)))
    for m in (3,4):
        for n in (3,4):
            matrices = set()
            states = rim_states(n)
            def encode(options):
                return sum(1 << states.index(s) for s in set(options))
            for positions in combinations(range(m+n),m):
                word = ''.join('L' if i in positions else 'U' for i in range(m+n))
                if not simple_cycle(word):
                    continue
                low, high = lists(word)
                for j in range(m):
                    rotated = low[j:]+low[:j]
                    matrices.add(tuple(encode(route(rotated,high,s))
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
