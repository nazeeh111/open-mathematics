"""Full replay in projective quaternion coordinates, independent of words.py."""
from array import array
from collections import Counter

Q = 53
N = Q*(Q*Q-1)
INV = [0]+[pow(u,-1,Q) for u in range(1,Q)]
COLS = ((-1,-1),(-1,1),(1,-1),(1,1))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def code(a,b,c,d):
    a,b,c,d = a%Q,b%Q,c%Q,d%Q
    k = INV[a or b or c or d]
    require(k, "zero")
    return (((a*k%Q)*Q+b*k%Q)*Q+c*k%Q)*Q+d*k%Q


def neighbours(x):
    t,d = divmod(x,Q)
    t,c = divmod(t,Q)
    a,b = divmod(t,Q)
    # Multiply a+bi+cj+dk on the right by i+uj+vk.
    return [code(-b-c*u-d*v, a+c*v-d*u, a*u+d-b*v, a*v+b*u-c)
            for u,v in COLS]


def generate():
    start = code(1,0,0,0)
    ix = {start: 0}
    queue = [start]
    edge = array("I")
    dist = bytearray([0])
    girth = N
    for i,h in enumerate(queue):
        for u in neighbours(h):
            j = ix.get(u)
            if j is None:
                j = len(queue)
                queue.append(u)
                ix[u] = j
                dist.append(dist[i]+1)
            elif dist[j] >= dist[i]:
                # A non-tree edge gives a closed walk through the root.
                # This is the length of a shortest cycle when minimized
                # over these edges in this vertex-transitive graph.
                girth = min(girth, 1+dist[i]+dist[j])
            edge.append(j)
    require(len(queue) == N and len(edge) == 4*N and girth == 16, "group or girth")
    for i in range(N):
        require(len(set(edge[4*i:4*i+4])) == 4, "parallel")
        for c in range(4):
            j = edge[4*i+c]
            require(i != j and edge[4*j+c] == i, "involution")
    print("Order, girth, diameter", len(queue), girth, max(dist))
    return edge


def cycle(edge, start, c):
    seq = [start]
    while True:
        x = edge[4*seq[-1]+c]
        if x == start:
            break
        seq.append(x)
        c ^= 1
        require(len(seq) <= 54, "factor length")
    require(len(seq) == len(set(seq)) == 54, "alternation")
    return seq


def check_distance(edge, marks):
    # Multi-source distance from both endpoints, independently for each mark.
    for a,b in marks:
        close = {a,b}
        for _ in range(5):
            close.update([edge[4*u+c] for u in close for c in range(4)])
        for x,y in marks:
            if x != a:
                require(x not in close and y not in close, "close marks")


def replay():
    edge = generate()
    marked_cycle = cycle(edge,0,0)
    marks = [(marked_cycle[i],marked_cycle[i+1]) for i in (0,7,14)]
    check_distance(edge,marks)
    # Each occurrence is checked against a fresh incidence list of the
    # assembled graph. A used edge consumes one slot at each end.
    n = 2*N+3
    adj = array("I", [n])*(4*n)
    for h in range(2):
        base = N*h
        for i,v in enumerate(edge):
            adj[4*base+i] = base+v
        for j,(a,b) in enumerate(marks):
            z = 2*N+j
            for k,(x,y) in enumerate(((a,b),(b,a))):
                row = 4*(base+x)
                adj[adj.index(base+y,row,row+4)] = z
                adj[4*z+2*h+k] = base+x
    for u in range(n):
        row = set(adj[4*u:4*u+4])
        require(len(row) == 4 and u not in row and max(row) < n, "not simple quartic")

    counts = Counter()
    def take(vs):
        k = len(vs)
        require(k >= 4 and k%2 == 0 and len(set(vs)) == k, "cycle")
        for u,v in zip(vs,vs[1:]+vs[:1]):
            for x,y in ((u,v),(v,u)):
                adj[adj.index(y,4*x,4*x+4)] = n
        counts[k] += 1
    for c in (0,2):
        seen = bytearray(N)
        for i in range(N):
            if seen[i]:
                continue
            seq = cycle(edge,i,c)
            for v in seq:
                require(not seen[v], "factor overlap")
                seen[v] = 1
            if i == c == 0:
                continue
            take(seq)
            take([v+N for v in seq])
    for j,(a,b) in enumerate(((0,7),(7,14),(14,54))):
        segment = [marked_cycle[i%54] for i in range(a+1,b+1)]
        take([2*N+j]+segment+[2*N+(j+1)%3]+[N+v for v in reversed(segment)])
    require(adj.count(n) == 4*n, "edge omitted")
    require(counts == {16:2,54:11022,82:1}, "cycle lengths")
    print("Checked all vertices and edges", n, 2*n)
    print("PASS by length", dict(sorted(counts.items())))


if __name__ == "__main__":
    replay()
