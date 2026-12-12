"""Construct marked cone paths from cyclic true facet lists (Python 3.10+)."""
from cone import assemble, color_rim, disk_at, incidence, require


def extend(graph, rim, red):
    """Exact backtracking. Reject precisely the insertions closing a same-color cycle."""
    color = {}

    def safe(x, i):
        targets = {y for y in graph[x] if color.get(y) == i}
        seen = set()
        for root in targets:
            if root in seen:
                return False
            stack = [root]
            while stack:
                z = stack.pop()
                if z not in seen:
                    seen.add(z)
                    stack.extend(y for y in graph[z] if color.get(y) == i and y not in seen)
        return True

    for x in sorted(rim):
        i = int(x in red)
        if not safe(x, i):
            return None
        color[x] = i
    # Explicit stack so long strips need no change of recursion limit.
    stack = []
    while len(color) < len(graph):
        x = max(graph.keys() - color.keys(), key=lambda z: (len(graph[z] & color.keys()), -z))
        choices = [i for i in (0, 1) if safe(x, i)]
        while not choices:
            if not stack:
                return None
            x, choices = stack.pop()
            del color[x]
        color[x] = choices.pop()
        stack.append((x, choices))
    return color


def marked(facets, v, start, finish=None):
    """At v prescribe one or both rim edges. None means no matching cone."""
    owners, incident = incidence(facets)
    disk, edges, rim, graph = disk_at(facets, owners, incident, v)
    require(start in edges and (finish is None or finish in edges and finish != start),
            'invalid rim marks')
    for end in edges if finish is None else [finish]:
        if end == start:
            continue
        red = {start[0]}
        for x in list_queue(red):
            for y in graph[x] & rim:
                e = tuple(sorted((x, y)))
                if e in edges and e not in (start, end):
                    red.add(y)
        color = extend(graph, rim, red)
        if color is not None:
            ordered = [start] + [e for e in edges if e != start]
            return assemble(v, disk, ordered, color)
    return None


def list_queue(vertices):
    done = set()
    while vertices - done:
        v = min(vertices - done)
        done.add(v)
        yield v


def triangle_free(facets):
    owners, incident = incidence(facets)
    for v in sorted(incident):
        if len(incident[v]) != 3:
            continue
        disk, edges, rim, graph = disk_at(facets, owners, incident, v)
        red = color_rim(edges, owners)
        if red is not None:
            color = extend(graph, rim, red)
            if color is not None:
                return assemble(v, disk, edges, color)
    return None
