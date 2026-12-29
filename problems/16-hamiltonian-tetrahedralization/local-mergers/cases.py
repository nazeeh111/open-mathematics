"""Verify local reductions of a cycle factor.  Python 3.10+, standard library."""

from collections import Counter, deque
from functools import cache
from itertools import combinations, product


def signs(n, word):
    """Give genuine homogeneous coordinates for every consecutive sign word."""
    h = [0, 0, 0]
    for sign in word:
        h.append(3*h[-1] - 3*h[-2] + h[-3] + sign)
    scale = 4*max(map(abs, h)) + 1
    vertices = {'a': (0, 0, 1, 0), 'b': (0, 0, 0, 1)}
    for i in range(n+1):
        t = scale*i*i
        vertices[str(i)] = (1, i, t, t+h[i])
    return vertices


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**k * u *
               determinant([r[:k]+r[k+1:] for r in rows[1:]])
               for k, u in enumerate(rows[0]))


def moves(vertices, consecutive=True):
    """Five-point circuits by alternating deleted minors, no route table."""
    for points in combinations(vertices, 5):
        support = frozenset(points)
        rim = [int(v) for v in points if v not in 'ab']
        if consecutive and len(rim) >= 4 and max(rim)-min(rim) != 3:
            continue
        coeff = [(-1)**i * determinant([vertices[w] for w in points if w != v])
                 for i, v in enumerate(points)]
        if 0 in coeff:
            continue
        left = [v for v, x in zip(points, coeff) if x > 0]
        right = [v for v, x in zip(points, coeff) if x < 0]
        if len(left) == 3:
            left, right = right, left
        assert len(left) == 2 and len(right) == 3
        yield (frozenset(support-{v} for v in left),
               frozenset(support-{v} for v in right))


def side(v, i):
    return frozenset((v, str(i), str(i+1)))


def axial(i):
    return frozenset(('a', 'b', str(i), str(i+1)))


def candidates(n, word):
    """Enumerate positive sequences on at most five consecutive old cells."""
    flips = list(moves(signs(n, word)))
    old = tuple(map(axial, range(n)))
    initial = frozenset(old)
    pending = deque([initial])
    seen = {initial}
    while pending:
        mesh = pending.popleft()
        if len(mesh) == n+5:
            continue
        for source, target in flips:
            if source <= mesh and not target & mesh:
                new = (mesh-source) | target
                changed = [i for i, q in enumerate(old) if q not in new]
                if new in seen or max(changed)-min(changed) >= 5:
                    continue
                seen.add(new)
                pending.append(new)
                yield new


def selections(mesh, contacts):
    """Solve degree equations and reject closed internal circuits."""
    cells = list(mesh)
    index = range(len(cells))
    graph = [{j for j in index if len(t & cells[j]) == 3} for t in cells]
    ends = [next(i for i in index if f <= cells[i]) for f in contacts]
    needs = [2-ends.count(i) for i in index]
    if min(needs) < 0:
        return

    def search(free, remaining, edges):
        if free:
            positive = {i for i in free if remaining[i]}
            def score(i):
                return min(remaining[i], len(graph[i] & positive)-remaining[i])
            i = min(free, key=score)
            for neighbors in combinations(graph[i] & positive, remaining[i]):
                nxt = remaining.copy()
                for j in neighbors:
                    nxt[j] -= 1
                yield from search(free-{i}, nxt, edges+[(i,j) for j in neighbors])
            return
        adj = [[] for _ in cells]
        for i, j in edges:
            adj[i].append(j)
            adj[j].append(i)
        for j, i in enumerate(ends):
            adj[i].append(-j-1)
        visited, result = set(), []
        for j, i in enumerate(ends):
            if i in visited:
                continue
            prev = -j-1
            while i >= 0:
                assert i not in visited
                visited.add(i)
                u, v = adj[i]
                prev, i = i, (u if v == prev else v)
            result.append((j, -i-1))
        if len(visited) == len(cells):
            yield tuple(result)

    yield from search(set(index), needs, [])


def words(length, count):
    """Exactly 'count' paths in the old band of consecutive sectors."""
    if count == 0:
        if not length:
            yield ''
        return
    for width in range(1, length+1):
        opts = ['X'] if width == 1 else [s+'-'*(width-2)+t
                                        for s, t in product('AB', repeat=2)]
        for tail in words(length-width, count-1):
            for head in opts:
                yield head + tail


def contacts(word):
    return [side(r.lower(), i) for i, c in enumerate(word)
            for r in 'AB' if c in (r, 'X')]


def pairings(items):
    if not items:
        yield ()
    else:
        for j in range(1, len(items)):
            for rest in pairings(items[1:j]+items[j+1:]):
                yield ((items[0],items[j]),)+rest


@cache
def components(inside, outside):
    color = list(range(2*len(inside)))
    for i, j in inside + outside:
        color = [color[i] if c == color[j] else c for c in color]
    return len(set(color))


def audit(n, word):
    wanted = {}
    old = frozenset(map(axial, range(n)))
    for k in (2, 3):
        inner = tuple((2*j, 2*j+1) for j in range(k))
        requests = {(p, components(inner, p)) for p in pairings(list(range(2*k)))
                    if components(inner, p) > 1}
        for w in words(n, k):
            assert set(selections(old, contacts(w))) == {inner}
            wanted[w] = requests.copy()
    count = sum(map(len, wanted.values()))
    seen = Counter()
    for mesh in candidates(n, word):
        for w in list(wanted):
            for path in selections(mesh, contacts(w)):
                for outer, number in list(wanted[w]):
                    if components(path, outer) == number - 1:
                        seen[len(mesh)-n] += 1
                        wanted[w].remove((outer, number))
                if not wanted[w]:
                    del wanted[w]
                    break
        if not wanted:
            break
    failures = {'XX'} if n == 2 else set()
    if n == 4 and word in ((1,-1), (-1,1)):
        failures.add('AAAA' if word[0] == 1 else 'BBBB')
    assert set(wanted) == failures, (word, wanted)
    assert sum(seen.values()) + len(failures) == count
    return count, len(failures), seen


def main():
    total = Counter()
    for n in range(2, 7):
        cases, failures, costs = 0, 0, Counter()
        for word in product((1,-1), repeat=n-2):
            a, b, c = audit(n, word)
            cases += a
            failures += b
            costs.update(c)
        print(n, 'sectors, tests', cases, 'exceptions', failures,
              'first successful costs', sorted(costs.items()), flush=True)
        total.update(cases=cases, failures=failures)
    print('Total', dict(total))


if __name__ == '__main__':
    main()
