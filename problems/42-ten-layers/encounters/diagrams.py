"""Enumerate active two-layer openings for the centre, with no saturation rule."""
from centres import encode, require


def matchings(free):
    if not free:
        yield ()
        return
    i, rest = free[0], free[1:]
    yield from matchings(rest)
    for j in rest:
        for r in matchings(tuple(k for k in rest if k != j)):
            yield ((i, j),)+r


def generators(n, p):
    for i in range(p-1):
        q = list(range(n))
        a = i*2
        q[a:a+4] = q[a+2:a+4]+q[a:a+2]
        yield q
    for j in range(2*p, n-1):
        q = list(range(n))
        q[j:j+2] = [j+1, j]
        yield q


def openings(n):
    choices = list(matchings(tuple(range(n))))
    for p in range(n//2+1):
        a = tuple((i, i+1) for i in range(0, 2*p, 2))
        todo = {r for r in choices if set(a).isdisjoint(r)}
        moves = list(generators(n, p))
        for b in sorted(todo):
            if b not in todo:
                continue
            todo.remove(b)
            queue = [b]
            for r in queue:
                for g in moves:
                    moved = tuple(sorted((min(g[i], g[j]), max(g[i], g[j])) for i, j in r))
                    if moved in todo:
                        queue.append(moved)
                        todo.remove(moved)
            yield encode((a, b), n), len(queue)
        require(not todo, "unfinished opening orbit")


if __name__ == "__main__":
    for code, _ in openings(9):
        print(code)
