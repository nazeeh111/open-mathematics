"""One-sided records on both orientations of the two prime examples.

The path and cycle counts use the compressed graphs directly. The weights
of their 125 possible states come from the labelled exterior, not a fit
to observed reversal totals.
"""
from collections import Counter
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("This program requires assertions")
here = Path(__file__).resolve().parent


def bit(i):
    return 1 << i


def vertices(mask):
    while mask:
        t = mask & -mask
        yield t.bit_length()-1
        mask ^= t


def data(n):
    line = lambda name: (here/name).read_text().splitlines()
    src = line('score-basin-W.txt' if n == 18 else 'score-basin-harden-check.txt')
    g = list(map(int, src[int(n == 18)].split()[1:]))
    assert len(g) == n
    base = int(src[int(n == 27)].split()[-1])
    changes = {}
    for row in (src[2:] if n == 18 else line('score-basin-harden-all.txt')):
        if not row[0].isdigit():
            continue
        i, j, *totals, v = map(int, row.split())
        assert v == (totals[0]-base if n == 18 else totals[0]-1-totals[1])
        for step in range(3):
            assert g[i] & bit(j) and (i,j) not in changes
            changes[i,j] = v
            i, j = (a//3*3+(a+1) % 3 for a in (i,j))
    assert len(changes) == n*(n-1)//2
    return g, base, changes


def inventory(g, blocks):
    # For each pivot slot retain -1 if still empty, otherwise the
    # mask of pivots beaten by the last vertex in the slot.
    empty = (-1,)*3
    dp = Counter({empty:1})
    inside = 0
    for block in blocks:
        mask = sum(map(bit,block))
        choices = Counter()
        for start in block:
            def extend(last, used):
                nonlocal inside
                key = used, start, g[last] & 7
                choices[key] += 1
                if start == min(vertices(used)) and g[last] & bit(start):
                    inside += 1
                for x in vertices(g[last] & mask & ~used):
                    extend(x, used | bit(x))
            extend(start,bit(start))

        table = {}
        result = Counter()
        for old, freq in dp.items():
            occupied = tuple(x >= 0 for x in old)
            if occupied not in table:
                local = Counter({(0,()):1})
                for i in range(3):
                    options = Counter({(0,-1):1})
                    for (used, a, out), f in choices.items():
                        if occupied[i] or g[i] & bit(a):
                            options[used,out] += f
                    nxt = Counter()
                    for (used,word), f in local.items():
                        for (extra,target), weight in options.items():
                            if not (used & extra):
                                nxt[used|extra,word+(target,)] += f*weight
                    local = nxt
                packed = Counter()
                for (_,word), f in local.items():
                    packed[word] += f
                table[occupied] = packed
            for word, f in table[occupied].items():
                after = tuple(x if x >= 0 else y for x,y in zip(word,old))
                result[after] += freq*f
        dp = result
    # A cycle with just one pivot and no side vertex uses no core arc.
    packed = Counter()
    for state, f in dp.items():
        if state.count(-1) == 2:
            i = next(i for i,z in enumerate(state) if z >= 0)
            if state[i] & bit(i):
                inside += f
        key = tuple((z & ~bit(i)) if z >= 0 else z for i,z in enumerate(state))
        packed[key] += f
    assert packed[empty] == 1
    return packed,inside


def compress(h,state):
    rows = list(h)
    mandatory = 0
    for i,z in enumerate(state):
        if z >= 0:
            mandatory |= bit(i)
            rows[i] = z | (bit(len(h))-8)
    return rows,mandatory


def cycles(h,mandatory):
    # Least starting label. Two steps are legal if a pivot stands for
    # a nonempty path. No compressed loops are included here.
    answer = 0
    for v in range(len(h)-1):
        if (bit(v)-1) & mandatory:
            break
        def visit(last,free):
            val = int(bool(h[last] & bit(v)) and not (free & mandatory))
            return val+sum(visit(x,free ^ bit(x)) for x in vertices(h[last]&free))
        answer += visit(v,bit(len(h))-bit(v+1))
    return answer


def endpoints(h,mandatory):
    n = len(h)
    paths = []
    for i in range(n):
        out = [0]*n
        layer = {(bit(i),i):1}
        while layer:
            nx = Counter()
            for (used,j),count in layer.items():
                if not mandatory & ~used:
                    out[j] += count
                for y in vertices(h[j] & ~used):
                    nx[used|bit(y),y] += count
            layer = nx
        paths.append(out)
    return paths


def flip(h,i,j):
    g = h.copy()
    g[i] ^= bit(j)
    g[j] ^= bit(i)
    return g


def test(n,s,dual):
    g, total, changes = data(n)
    if dual:
        g = [row ^ (bit(n)-1) ^ bit(i) for i,row in enumerate(g)]
    blocks = []
    i = 3
    for m in ([3]*5 if n == 18 else [6,3,3,3,3,6]):
        blocks.append(list(range(i,i+m)))
        i += m
    if dual:
        blocks.reverse()
    for a,left in enumerate(blocks):
        for right in blocks[a+1:]:
            assert all(g[x] & bit(y) for x in left for y in right)
    pivots = [0,1,2]
    names = []
    while len(names)<s:
        names = blocks.pop() + names
    assert len(names)==s
    names = pivots+names
    h = [sum(bit(j) for j,y in enumerate(names) if g[x]&bit(y)) for x in names]
    arcs = [(i,j) for i,row in enumerate(h) for j in vertices(row)]
    assert len(arcs)==(s+3)*(s+2)//2
    def labels(e):
        a,b = (names[x] for x in e)
        return (b,a) if dual else (a,b)
    records, constant = inventory(g,blocks)
    states = list(product(*[[-1]+[a for a in range(8) if not a & bit(i)]
                            for i in pivots]))
    assert len(states)==125 and set(records)<=set(states)
    coef = {e:[] for e in arcs}
    before = []
    for state in states:
        rows, mandatory = compress(h,state)
        before.append(cycles(rows,mandatory))
        p = endpoints(rows,mandatory)
        for i,j in arcs:
            a = 0 if mandatory & bit(j) else p[i][j] - (mandatory == 0)
            b = 0 if mandatory & bit(i) else p[j][i]
            coef[i,j].append(a-b)
    weights = [records[x] for x in states]
    assert weights[0] == 1
    def combine(values):
        return sum(a*v for a,v in zip(weights,values))
    assert constant + combine(before) == total
    for e in arcs:
        assert combine(coef[e]) == changes[labels(e)]
    robust = [e for e in arcs if coef[e][0]<0 and max(coef[e])<=0]
    print('order',n,'side',s,'dual',int(dual),'total',total,'unaffected',constant,
          'positive states',len(records),'core reversals',len(arcs),'uniform',len(robust))
    # Verify representative reversals by changing the core before substitution.
    classes = set()
    for i,j in robust:
        a,b = labels((i,j))
        tag = a//3,b//3,(b-a)%3
        if tag in classes:
            continue
        classes.add(tag)
        values = coef[i,j]
        after = [cycles(*compress(flip(h,i,j),state)) for state in states]
        assert [x-y for x,y in zip(after,before)] == values
        print('arc',a,b,'empty',values[0],'largest other',max(values[1:]),
              'new total',constant+combine(after))
    print('representatives',len(classes),flush=True)


if __name__=='__main__':
    for n,s in [(18,3),(18,6),(27,6)]:
        for dual in (False,True):
            test(n,s,dual)
