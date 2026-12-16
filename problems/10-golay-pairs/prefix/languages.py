"""Reconstruct the primitive filters and the complete languages they admit."""
from collections import Counter, defaultdict
from itertools import product
from math import factorial, gcd
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
LETTERS = tuple(product((1, -1), repeat=2))


def dil(w):
    return gcd(*(i for i, x in enumerate(w) if x))


def relatives(w, p):
    t = tuple(x * pow(w[-1], -1, p) % p for x in reversed(w))
    return {tuple(x * s**i % p for i, x in enumerate(a)) for a in (w, t) for s in (1, -1)}


def primitive(w, p):
    a, b = list(w), list(reversed(w))
    while b:
        while len(a) >= len(b):
            c = a[-1]*pow(b[-1], -1, p)
            for j, x in enumerate(b, len(a)-len(b)):
                a[j] = (a[j] - c*x) % p
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return len(a) == 1


def sign_words(p, w, root):
    d = len(w)-1
    steps = {}
    for a, b in LETTERS:
        v = tuple((a*x-root*b*y) % p for x,y in zip(w[::-1],w))
        steps.setdefault(-v[0] % p, []).append(((a,b),v[1:]))
    zero = (0,)*d
    states = [zero]
    rev = {zero:[]}
    edges = defaultdict(list)
    for u in states:
        for label, v in steps.get(u[0],[]):
            z = tuple((x+y)%p for x,y in zip(u[1:]+(0,),v))
            if z not in rev:
                rev[z] = []
                states.append(z)
            rev[z].append(u)
            edges[u].append((label,z))
    active = {zero}
    queue = [zero]
    for z in queue:
        for u in rev[z]:
            if u not in active:
                queue.append(u)
                active.add(u)
    stack = set()
    blocks = []
    def visit(u, word):
        if u==zero and word:
            blocks.append(word)
            return
        if u in stack:
            raise ValueError(('nontrivial cycle',p,w))
        stack.add(u)
        for col,v in edges[u]:
            if v in active:
                visit(v,word+(col,))
        stack.remove(u)
    visit(zero,())
    return len(states), len(active), sorted(blocks)


def check_word(w,p,lam,v):
    for i in range(len(w)+len(v)-1):
        val = sum(x*v[i-j][0]-lam*y*v[i-j][1]
                  for j,(x,y) in enumerate(zip(w[::-1],w)) if 0<=i-j<len(v))
        assert val%p==0


def gram(a,b):
    out = Counter()
    for i, (x,y) in enumerate(a):
        for j, (u,v) in enumerate(b):
            out[j-i] += x*u+y*v
    return [[i,c] for i,c in sorted(out.items()) if c]


def analyse(w,p):
    lam = next(i for i in range(1,p) if (i*i+1)%p==0)
    assert w[0]==1 and w[-1] in (lam,p-lam)
    assert primitive(w,p) and dil(w)==1
    states,active,words = sign_words(p,w,lam)
    for v in words:
        check_word(w,p,lam,v)
    if len(words)!=4 or len(set(map(len,words)))!=1:
        raise ValueError(('unusual dictionary',p,w,states,active,Counter(map(len,words))))
    a,b = words[0:2]
    assert words[2:] == [tuple((-x,-y) for x,y in v) for v in (b,a)]
    u,v = [tuple(((x+s*r)//2,(y+s*t)//2) for (x,y),(r,t) in zip(a,b)) for s in (1,-1)]
    f = gram(u,u)
    assert not gram(u,v) and gram(v,v)==f and [0,len(a)] in f
    return len(a),f,states,active,a,b


FIELDS = (5,13,17,29,37,41,53,61,73)


def expected(through):
    # The first omitted prime fails the necessary bound at j=p-1.
    assert 2 <= through <= 16
    keys = []
    for d in range(2,through+1):
        width = 5+(d>10)+(d>12)+(d>14)
        limit = FIELDS[width]
        assert limit**(limit-1-d)>factorial(limit-1)
        keys.extend((d,p) for p in FIELDS[:width])
    assert [p for p in range(5,74,4) if all(p%v for v in range(2,p))]==list(FIELDS)
    return keys


def catalog(paths, through=16):
    all_words = defaultdict(dict)
    groups = []
    for path in paths:
        pending = {}
        for line in path.read_text().splitlines():
            code,deg,field,*data = line.split()
            key = d,p = int(deg),int(field)
            lam = next(i for i in range(1,p) if (i*i+1)%p==0)
            if code=='word':
                n,*w = map(int,data)
                assert d+1 == len(w) and n > d and w[0] == 1 and w[-1] == lam
                assert all(0<=z<p for z in w) and tuple(w) not in pending
                pending[tuple(w)] = (key,n)
                continue
            assert code=='group'
            root,nodes,unique,extensions,visits,ends,count = map(int,data)
            assert root==lam and count==len(pending)
            assert nodes>0 and visits>=extensions
            assert 2**(2*d-3+(d%2)) >= unique >= extensions >= ends >= count
            for w,(group,n) in pending.items():
                assert key==group
                for v in relatives(w,p):
                    assert all_words[d].setdefault((p,v),n)==n
            groups.append(key)
            pending.clear()
        assert not pending
    assert groups==expected(through), 'missing, duplicated or misordered degree/prime group'
    print('complete group list', len(groups))
    return all_words


def test(paths, write=None, through=16):
    db = catalog(paths, through)
    results = []
    for d,records in sorted(db.items()):
        counter = Counter()
        for (p,w),n in sorted(records.items()):
            assert p in (5,13)
            k=dil(w)
            if k>1:
                assert w[::k][-1] and db[d//k][p,w[::k]]*k==n
                counter[p,'dilation',n]+=1
                continue
            l,f,states,active,a,b = analyse(w,p)
            assert l==n
            if len(f)==1:
                assert l in (10,20,26,40,52,80)
            counter[p,'constant' if len(f)==1 else 'excluded',n]+=1
            def signs(v):return [''.join('+' if r[i]>0 else '-' for r in v) for i in (0,1)]
            results.append([p,w,l,f,states,active,signs(a),signs(b)])
        print(d,len(records),sorted(counter.items()),flush=True)
    if write:
        write.write_text(''.join(json.dumps(x,separators=(',',':'))+'\n' for x in results))


if __name__=='__main__':
    if not __debug__:raise ValueError('enable assertions')
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('records',nargs='+',type=Path)
    a.add_argument('--write',type=Path)
    a.add_argument('--through',type=int,choices=range(2,17),default=16)
    params = a.parse_args()
    test(params.records,params.write,params.through)
