"""Build explicit positive examples of the cubic construction."""
from functools import cache
from itertools import product


def edge(a, b):
    return tuple(sorted((a, b)))


def cycle_edges(C):
    return [edge(x, y) for x, y in zip(C, C[1:]+C[:1])]


def petersen():
    return sorted(cycle_edges(list(range(5))) + cycle_edges([5,7,9,6,8])
                  + [(j, j+5) for j in range(5)])


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b


def solve(rows, w):
    """Coefficients of a row combination with target w."""
    pivots = {}
    for j, x in enumerate(rows):
        a = 1 << j
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x, a
                break
            y, b = pivots[k]
            x ^= y
            a ^= b
    a = 0
    while w:
        if w.bit_length() not in pivots:
            return None
        y, b = pivots[w.bit_length()]
        w ^= y
        a ^= b
    return a


def linear(rows, target, n):
    """Solve value equations by transposing."""
    cols = [sum(1 << j for j,r in enumerate(rows) if r >> i & 1) for i in range(n)]
    return solve(cols, target)


def peel(W, loops):
    out = []
    for x in W:
        if x in out:
            i = out.index(x)
            loops.append(out[i:])
            out = out[:i]
        out.append(x)
    return out


def adjacency(n, E):
    A = [[] for _ in range(n)]
    for r, (x,y) in enumerate(E):
        A[x].append((r,y))
        A[y].append((r,x))
    return A


def split(A, S, ends=()):
    """Peel trails from an edge set, starting with an open trail if needed."""
    loops, P = [], []
    while S:
        x = ends[0] if ends and not P else next(
            v for v,row in enumerate(A) if any(S >> e & 1 for e,y in row))
        W = [x]
        while any(S >> e & 1 for e,y in A[x]):
            j,y = next((e,y) for e,y in A[x] if S >> e & 1)
            W.append(y)
            x = y
            S ^= 1 << j
        Y = peel(W,loops)
        if ends and not P:
            assert (Y[0],Y[-1]) == ends
            P = Y
        else:
            assert len(Y) == 1
    return P,loops


def triangle(A, n, fixed):
    """Only search transitions at free sites. Split repeated free visits."""
    transitions = {}
    free = [x for x in range(n) if x not in fixed]
    for ds in product((1,2,3),repeat=len(free)):
        for x,d in (fixed | dict(zip(free,ds))).items():
            for i,(e,y) in enumerate(A[x]):
                transitions[x,e] = A[x][i ^ d]
        used, paths, loops = set(), [], []
        for a in list(range(n,n+3))+list(range(n)):
            for e,y in A[a]:
                if e in used:
                    continue
                W = [a]
                while e not in used:
                    used.add(e)
                    W.append(y)
                    if y >= n:
                        break
                    e,y = transitions[y,e]
                body = W[:-1] if a < n else W
                visits = [x for x in body if x in fixed]
                if len(set(visits)) < len(visits) or (a >= n and W[-1] == a):
                    break
                P = peel(W,loops)
                if a >= n:
                    paths.append(P)
                else:
                    assert len(P)==1
            else:
                continue
            break
        else:
            assert len(paths)==3
            return paths,loops
    raise ValueError("no triangle for these transitions")


@cache
def build_piece(m, signs):
    n = 4*m+1
    E = [(j,(j+1)%n) for j in range(n)]
    for j in range(n):
        if j in (1,3,8):
            v = n+(1,3,8).index(j)
            E.extend([(j,v),(v,(j+3)%n)])
        else:
            E.append((j,(j+3)%n))
    A = adjacency(n+3,E)
    total = signs.bit_count() % 2
    ports = [1 << A[n+j][0][0] for j in range(3)]
    endpoints = [sum(1 << e for e,y in row) for row in A]
    bypass = [{}, {}, {}]
    triples = closed = None
    for shift in (0,1):
        I = [4*j+t+shift for j in range(m) for t in range(2)]
        diffs = [(1 << A[u][0][0]) ^ (1 << A[u][d][0]) for u in I for d in (1,2)]
        for flags in range(8):
            h = signs
            for i in bits(flags):
                h ^= ports[i]
            word = solve(diffs+endpoints,h)
            if word is None:
                continue
            rhs, fixed = 0, {}
            for p,v in enumerate(I):
                b,c = (word >> (2*p))&1, (word >> (2*p+1))&1
                rhs |= (c+2*b) << (2*p)
                fixed[v] = (1 if b and not c else 2 if c and not b else 3)
            if triples is None:
                triples = triangle(A,n,fixed)
            for i in range(-1,3):
                if i==-1:
                    if flags or closed is not None:
                        continue
                    ends, odd = (),0
                else:
                    if flags >> i & 1:
                        continue
                    ends = tuple(n+j for j in range(3) if i!=j)
                    odd = sum(1<<v for v in ends)
                X = linear(endpoints+diffs, odd | (rhs << len(endpoints)), len(E))
                assert X is not None
                opposite = (1 << len(E))-1
                J = set(range(n))-set(I)
                W = sum(1 << j for j,(a,b) in enumerate(E)
                        if all(x in J or x>=n for x in (a,b)))
                for v in range(n,n+3):
                    if (W & endpoints[v]).bit_count()==1:
                        W &= ~endpoints[v]
                assert not any((W & r).bit_count()%2 for r in endpoints+diffs)
                for S in (X,X^W):
                    P,L = split(A,S,ends)
                    R,Y = split(A,opposite^S,ends)
                    if i==-1:
                        closed = L+Y
                        break
                    b = (signs & S).bit_count()%2
                    if n+i not in P:
                        bypass[i].setdefault(b,([P,R],L+Y))
                    if n+i not in R:
                        bypass[i].setdefault(b^total,([R,P],L+Y))
    assert triples and all(bypass)
    if total:
        assert sum(len(b)==1 for b in bypass)<=1
    else:
        assert closed or all(len(b)==2 for b in bypass)
    return E,signs,total,triples,bypass,closed
