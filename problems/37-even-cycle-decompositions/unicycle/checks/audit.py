"""Checks of branch and cycle equations and bonds. Standard Python 3.10+."""
if not __debug__: raise ValueError('run with assertion checking')
from collections import deque, Counter
from functools import cache
from itertools import product, combinations, combinations_with_replacement

BITS = (0,1)
PAIRS = list(product(BITS, repeat=2))
def flag(a):
    return a[0] ^ a[1]

def vertex(incidences):
    """Incidences are (layer, bit at this end)."""
    assert len(incidences) == 4
    return all(len(bits := [b for j,b in incidences if j == k]) % 2 == 0
               and len(set(bits)) <= 1 for k in BITS)

def branch_table():
    table = {}
    for inputs in product(PAIRS, repeat=3):
        allowed = [set(), set()]
        for layers in product(BITS, repeat=3):
            below = [(j,p[j]) for j,p in zip(layers,inputs)]
            for j,b in PAIRS:
                if vertex(below+[(j,b)]):
                    allowed[j].add(b)
        outputs = tuple(product(*allowed))
        sums = tuple(sum(p[k] for p in inputs) % 2 for k in BITS)
        basic = tuple(b ^ (len(set(inputs)) == 3) for b in sums)
        assert basic in outputs
        assert flag(basic) == sum(map(flag,inputs)) % 2
        mixed = len(set(map(flag,inputs))) > 1
        if len(set(map(flag,outputs))) == 1:
            assert all(p[0] == sums[0] ^ mixed for p in outputs)
        table[inputs] = (basic, outputs)
    print('branch triples',len(table), 'flexible',sum(len(a)>1 for _,a in table.values()))
    return table

def cycle_table():
    # A state is 2*layer+bit on arrival at the current position.
    alphabet = set()
    for a,b in product(PAIRS, repeat=2):
        kind = ('A','S','B')[sum(x!=y for x,y in zip(a,b))]
        z = flag(a) if kind!='S' else 0
        matrix = [0]*4
        for p,u in PAIRS:
            for q,v in PAIRS:
                ok = any(vertex([(p,u),(q,v),(k,a[k]),(l,b[l])])
                         for k,l in PAIRS)
                if kind == 'A':
                    claimed = (u==v if p==q else (u,v)==(a[p],a[q]))
                if kind == 'B':
                    claimed = p!=q and u^v==1^z
                if kind == 'S':
                    claimed = ((p!=q or u==v) and
                               all(a[j]!=b[j] or a[j]==bit for j,bit in [(p,u),(q,v)]))
                assert claimed == ok,(a,b,p,u,q,v,claimed,ok)
                if ok:
                    matrix[2*p+u] |= 1<<(2*q+(v^1))
        alphabet.add((kind,z,tuple(matrix)))
    return alphabet

@cache
def compose(first,second):
    def forward(mask):
        out = 0
        for i,row in enumerate(second):
            if (mask>>i)&1:
                out |= row
        return out
    return tuple(map(forward,first))

def cycle_check(alphabet, forced):
    # Second pass distinguishes keeping and changing at equal positions.
    # Mask records flags present at equal positions in the first pass,
    # flags at which an extra switch is forced in the second pass.
    moves = set()
    for kind,z,matrix in alphabet:
        if kind=='A' and forced:
            for change in BITS:
                restricted = tuple(row & (3 << (2*((i//2)^change)))
                                   for i,row in enumerate(matrix))
                moves.add(('F' if change else 'K',z,restricted))
        else:
            moves.add((kind,z,matrix))
    start = (0,0,0,0,0,(1,2,4,8))
    seen = {start}
    todo = deque([start])
    checked = Counter()
    while todo:
        length,splits,mask,x,y,matrix = todo.popleft()
        closed = any((row>>i)&1 for i,row in enumerate(matrix))
        if length == 3:
            if splits == 0:
                if forced:
                    # At most one extra prescribed switch per equal flag.
                    assert closed == (x==0 and y==0)
                    checked['prescribed'] += 1
                else:
                    possible = (mask & (1<<y) if x else y==0 or mask==3)
                    assert closed == bool(possible)
                    checked['no splits'] += 1
            if splits == 2 and (not forced or mask==0):
                assert closed
                checked['even splits'] += 1
            if splits == 1 and not forced and mask:
                assert closed
                checked['one split and equal'] += 1
            if splits == 1 and not forced and not mask and not x and not y:
                assert closed
                checked['one split and balanced gap'] += 1
        for k,z,m in moves:
            if forced and k=='F' and (mask & (1<<z) or splits):
                continue
            if forced and mask and k=='S':
                continue
            s = [1,2,3,2][splits] if k=='S' else splits
            f = mask | ((1<<z) if k in ('A','F') else 0)
            change = int(k in ('B','F'))
            bit = (1^z if k=='B' else z if k=='F' else 0)
            t = (min(3,length+1),s,f,x^change,y^1^bit,compose(matrix,m))
            if t not in seen:
                seen.add(t)
                todo.append(t)
    print('cycle saturation', 'forced' if forced else 'ordinary',
          'states',len(seen),'tested',dict(checked))

def connected(adj, side):
    todo = side & -side
    seen = todo
    while todo:
        v = todo & -todo
        todo ^= v
        new = adj[v.bit_length()-1] & side & ~seen
        todo |= new
        seen |= new
    return seen == side

def bonds_check():
    for n in range(3,7):
        edges = list(combinations(range(n),2))
        allv = (1<<n)-1
        shores = range(1,1<<(n-1))
        good = [sum(1<<s for s in shores if (s&u).bit_count()%2)
                for u in range(1,allv+1) if u.bit_count()%2==0]
        common = [f&g for f,g in combinations_with_replacement(good,2)]
        ng = 0
        for subset in range(1<<len(edges)):
            if subset.bit_count()<n:
                continue
            adj = [0]*n
            for j,(a,b) in enumerate(edges):
                if subset & (1<<j):
                    adj[a] |= 1<<b
                    adj[b] |= 1<<a
            if min(map(int.bit_count,adj)) < 2:
                continue
            if not all(connected(adj,allv^(1<<v)) for v in range(n)):
                continue
            ng += 1
            bonds = sum(1<<s for s in shores if connected(adj,s) and connected(adj,s^allv))
            assert all(bonds & bits for bits in common)
        print('bond order',n,'2-connected labelled graphs',ng,
              'unordered form pairs including identical',ng*len(common))

def compositions(total,k):
    if k==0:
        if total==0:
            yield ()
        return
    for s in range(1,total-k+2):
        for tail in compositions(total-s,k-1):
            yield (s,)+tail

@cache
def shapes(n):
    return tuple(sorted({tuple(sorted(children))
             for k in range(4) for sizes in compositions(n-1,k)
             for children in product(*(shapes(s) for s in sizes))}))

def rooted_tree(shape):
    children = []
    def visit(t):
        v = len(children)
        children.append([])
        for sub in t:
            children[v].append(visit(sub))
        return v
    visit(shape)
    return children

def pairings(residual):
    if not any(residual):
        yield ()
        return
    u = next(i for i,r in enumerate(residual) if r)
    options = [i for i,r in enumerate(residual) if i!=u and r]
    for ends in combinations_with_replacement(options,residual[u]):
        rem = residual.copy()
        rem[u] = 0
        for v in ends:
            rem[v] -= 1
        if min(rem)>=0:
            for tail in pairings(rem):
                yield tuple((u,v) for v in ends)+tail

def paired_cases(n):
    for shape in shapes(n):
        if len(shape)>2:
            continue
        tree = rooted_tree(shape)
        residual = [(2 if v==0 else 3) - len(ch) for v,ch in enumerate(tree)]
        for pairs in pairings(residual):
            assert len(pairs)==n
            yield tree,pairs

def path(edges,u,v):
    todo = [(u,)]
    while todo:
        p = todo.pop()
        if p[-1]==v:
            return p
        for a,b in edges:
            if b==p[-1]:
                a,b=b,a
            if a==p[-1] and b not in p:
                todo.append(p+(b,))
    raise AssertionError

def suppressed(tree,pairs):
    edges = [(v,c) for v,ch in enumerate(tree) for c in ch]
    contracted = tree[0][0]
    def sub(i):
        return i or contracted
    small = [(sub(u),sub(v)) for u,v in edges if (u,v)!=(0,contracted)]
    added = [(sub(u),sub(v)) for u,v in pairs]
    assert len(small)==len(tree)-2
    assert Counter(i for edge in small+added for i in edge)=={v:4 for v in range(1,len(tree))}
    q,z,m=0,0,0
    for k,((a,b),(u,v)) in enumerate(zip(pairs,added)):
        p = path(edges,a,b)
        s = path(small,u,v)
        assert len(s)==len(p)-(0 in p)
        q |= (len(p)%2)<<k
        z |= int(0 in p)<<k
        m |= (len(s)%2)<<k
    assert m and m==q^z and q.bit_count()%2==z.bit_count()%2==1
    return q,z,m

def main():
    branches=branch_table()
    alphabet=cycle_table()
    cycle_check(alphabet,False)
    cycle_check(alphabet,True)
    bonds_check()
    for n in [1,2,4,6]:
        count=Counter()
        for tree,pairs in paired_cases(n):
            suppressed(tree,pairs)
            count[len(tree[0])]+=1
        print('paired order',n,'cases grouped by root tree degree',dict(count))

if __name__=='__main__':
    main()
