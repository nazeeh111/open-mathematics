"""Replay the small-factor and halving tests, using the signed catalog.

Running without --rerun uses the recorded coincidences. The switch --rerun
rebuilds them from the odd factors and gcds in the catalog.
"""
from argparse import ArgumentParser
from collections import defaultdict, Counter, deque
from csv import DictReader
from itertools import product
from math import gcd
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'records'
CATALOG = ROOT.parent / 'ternary' / 'pairs.tsv'
SIGNS = (-1, 1)


def sites(row):
    return [j for j, c in enumerate(row) if c != '0']


def verify(a, b, w):
    assert len(a) == len(b)
    assert a[0] and a[-1] and b[0] and b[-1]
    for h in range(len(a)):
        c = sum(x*y for t in (a,b) for x,y in zip(t,t[h:]))
        assert c == (w if h == 0 else 0)


def rigid(a, b):
    # Row positions are unknowns. For each repeated positive difference
    # subtract the first occurrence from all others, then reduce modulo 101.
    rows, basis = {}, {}
    x, y = sites(a), sites(b)
    n = len(x)+len(y)
    assert gcd(*x,*y) == 1 and x != y and x != sites(b[::-1])
    for row, start in ((x,0),(y,len(x))):
        for i,u in enumerate(row):
            for j in range(i+1,len(row)):
                eq = [0]*n
                eq[start+i] = -1
                eq[start+j] = 1
                d = row[j]-u
                if d not in rows:
                    rows[d] = eq
                    continue
                z = [(a-b)%101 for a,b in zip(eq,rows[d])]
                for k in range(n):
                    if z[k] == 0:
                        continue
                    if k not in basis:
                        inv = pow(z[k],-1,101)
                        basis[k] = [(a*inv)%101 for a in z]
                        break
                    z = [(a-z[k]*b)%101 for a,b in zip(z,basis[k])]
    assert len(basis) == n-3


def bits(a):
    return ''.join('0' if x == '0' else '1' for x in a)


def binary_division(x, y):
    q = 0
    while x.bit_length() >= y.bit_length():
        d = x.bit_length()-y.bit_length()
        x ^= y << d
        q ^= 1 << d
    return q, x


def ray(a, b):
    x, y = (int(bits(t)[::-1], 2) for t in (a,b))
    f, g = x, y
    while g:
        f, g = g, binary_division(f, g)[1]
    p, r = binary_division(x, f)
    q, s = binary_division(y, f)
    assert not (r or s) and bin(p)[2:][::-1] == bin(q)[2:]
    return bin(q)[2:]


def read_catalog():
    table = [(2, '+', '+')]
    with CATALOG.open() as f:
        for record in DictReader(f, delimiter='\t'):
            w = int(record['weight'])
            a, b = record['row1'], record['row2']
            assert len(a) == int(record['length'])
            verify(expand(a,1,1),expand(b,1,1),w)
            rigid(a,b)
            table.append((w,a,b))
    assert Counter(t[0] for t in table) == {2:1, 5:1, 8:1, 10:8, 13:7, 16:15, 17:12}
    rays = defaultdict(set)
    for i,(w,a,b) in enumerate(table):
        if w%2 == 0:
            for u,v in orientations(a,b):
                rays[ray(u,v)].add((i,u,v))
    assert len(rays) == 33 and rays['1'] == {(0,'+','+')}
    for p in rays:
        assert p[0] == p[-1] == '1' and p[::-1] in rays
        assert len(p)<=11 and p.count('1') in (1,3,5,7)
        assert p=='1' or gcd(*sites(p))==1
    return table, rays


def orientations(a,b):
    for u,v in ((a,b),(b,a)):
        for r,s in product(SIGNS, repeat=2):
            yield u[::r],v[::s]


def input_file(table, names):
    lines = [f'{i} {w} {bits(a)} {bits(b)}' for i,(w,a,b) in enumerate(table) if w%2]
    return '\n'.join(lines+['0 0 0 0']+names)+'\n'


def expand(row, step, alt):
    assert step>0 or len(row)==1
    a = [0]*(1+(len(row)-1)*step)
    for i, c in enumerate(row):
        a[i*step] = {'+':1, '0':0, '-':-1}[c]*alt**i
    return a


def multiply(x,y,c=1,shift=0):
    # Complete x=(a,b) by (-reverse b,reverse a). The second column
    # receives the indicated sign and shift. A common translation is free.
    a,b = x
    d,e = y
    p = [0]*(len(a)+len(d)-1+abs(shift))
    q = p.copy()
    h = max(0,-shift)
    for i,(u,v) in enumerate(zip(a,b)):
        for j,t in enumerate(d):
            p[h+i+j] += u*t
            q[h+i+j] += v*t
        for j,t in enumerate(e):
            p[h+shift+len(a)-1-i+j] -= c*v*t
            q[h+shift+len(a)-1-i+j] += c*u*t
    return p,q


def canonical(x):
    def trim(a):
        i = next(j for j,c in enumerate(a) if c)
        h = next(j for j,c in enumerate(a[::-1]) if c)
        return a[i:len(a)-h]
    a,b = map(trim,x)
    m = sum(c*c for c in a+b)
    verify(a,b,m)
    assert gcd(*(i for r in (a,b) for i,c in enumerate(r) if c)) == 1
    def word(row,t):
        return ''.join('0+-'[c*t**j*row[0]] for j,c in enumerate(row))
    return min(tuple(sorted(min(word(r,t),word(r[::-1],t)) for r in (a,b))) for t in SIGNS)


def check_record(v, table, names):
    i,r,x,y,m,l,d,e,k,den = v
    assert 0<i<len(table) and 0<=r<=3 and m>0 and den>=1
    assert 0<=x<len(names) and 0<=y<len(names)
    w,a,b = table[i]
    assert w%2 and gcd(m,l)==den and gcd(m,l,d,e,k)==1
    p,q = names[x],names[y]
    assert (l==0)==(x==0) and (k==0)==(y==0) and min(k,l)>=0
    a,b = a[::-1] if r&1 else a, b[::-1] if r&2 else b
    terms = Counter(m*j+l*t for j in sites(a) for t in sites(p))
    terms.update(m*j+l*t+d for j in sites(b) for t in sites(p[::-1]))
    assert {j for j,t in terms.items() if t%2} == {e+k*j for j in sites(q)}


def classify(table,rays,names,triples):
    counts = Counter()
    shapes = defaultdict(set)
    def test(label, rows, w):
        assert all(t%2==0 for row in rows for t in row)
        assert sum(t*t for row in rows for t in row)==4*w
        counts[label,'signed'] += 1
        if any(abs(t)>2 for row in rows for t in row):
            return
        counts[label,'ternary'] += 1
        if w==1:
            return
        pair = canonical([[t//2 for t in row] for row in rows])
        shapes[label].add((w,*pair))

    # The empty middle has identical rays with identical scale and no offset.
    for p in names:
        k = int(p!='1')
        for (i,u,v),(j,a,b) in product(sorted(rays[p]),repeat=2):
            w = table[i][0]*table[j][0]//4
            counts[1,'oriented'] += 1
            if w>2*(len(u)+len(a)-1):
                continue
            counts[1,'room'] += 1
            for s,t,c in product(SIGNS,repeat=3):
                left = expand(b,k,t),expand(a,k,t)[::-1]
                right = expand(u,k,s),expand(v,k,s)
                test(1,multiply(left,right,c),w)

    for rec in triples:
        check_record(rec,table,names)
        i,r,x,y,m,l,d,e,k,_ = rec
        middle,a,b = table[i]
        p,q = names[x],names[y]
        h = 2*e+k*(len(q)-1)-m*(len(a)-1)-l*(len(p)-1)-d
        a,b = a[::-1] if r&1 else a, b[::-1] if r&2 else b
        counts[middle,'parity'] += 1
        for (j,u,v) in sorted(rays[p]):
            for (t,f,g) in sorted(rays[q]):
                counts[middle,'oriented'] += 1
                span = l*(len(u)-1)+m*(len(a)-1)+k*(len(f)-1)+abs(h)+abs(d)
                w = table[j][0]*table[t][0]*middle//4
                if w>2*(span+1):
                    continue
                counts[middle,'room'] += 1
                for sa,sb,sc,c1,c2,sign in product(SIGNS,repeat=6):
                    right = expand(u,l,sa),expand(v,l,sa)
                    center = expand(a,m,sb),[sign*z for z in expand(b[::-1],m,sb)]
                    left = expand(g,k,sc),expand(f,k,sc)[::-1]
                    test(middle,multiply(left,multiply(center,right,c1,d),c2,h),w)
    assert counts[1,'ternary']==872 and counts[5,'ternary']==512
    assert not (counts[13,'ternary'] or counts[17,'ternary'])
    return counts, shapes


def acyclic(a,b):
    # Two neighboring progressions of the covering problem. Each state
    # keeps the sites of both future sums already occupied.
    def mask(s):
        return sum(1<<i for i in sites(s))
    letters = ([(0,0),(mask(a),mask(b)),(mask(b[::-1]),mask(a[::-1]))])
    start = (0,0)
    states = [start]
    known = {start:0}
    graph = []
    for j,(x,y) in enumerate(states):
        for u,v in letters:
            if x&u or y&v:
                continue
            s,t = x|u,y|v
            nxt = s>>1,t>>1
            if nxt not in known:
                known[nxt]=len(states)
                states.append(nxt)
            graph.append((j,known[nxt],s&1,1-(t&1)))
    n = len(states)
    indegree = [0]*(n*n)
    adj = [[] for _ in indegree]
    for i,j,x,y in graph:
        for r,s,u,v in graph:
            if y==u:
                adj[i*n+r].append(j*n+s)
                indegree[j*n+s] += 1
    todo=deque(i for i,x in enumerate(indegree) if x==0)
    cnt=0
    while todo:
        i=todo.popleft()
        cnt+=1
        for j in adj[i]:
            indegree[j]-=1
            if not indegree[j]:
                todo.append(j)
    assert cnt==n*n
    return n, sum(map(len,adj))


def certificate(table,rays,names,triples):
    counts, grouped = classify(table,rays,names,triples)
    lines = ['middle parity oriented room signed ternary classes']
    for u in (1,5,13,17):
        lines.append(' '.join(map(str,[u]+[counts[u,k] for k in
            ('parity','oriented','room','signed','ternary')]+[len(grouped[u])])))
    lines.append('middle weight row1 row2 max_states max_edges')
    for u in (1,5):
        for w,a,b in sorted(grouped[u]):
            rigid(a,b)
            sizes=[acyclic(x,y) for x,y in orientations(a,b)]
            lines.append(f'{u} {w} {a} {b} {max(x for x,y in sizes)} {max(y for x,y in sizes)}')
    assert Counter((u,w) for u,t in grouped.items() for w,a,b in t)=={
        (1,16):1,(1,20):8,(1,25):7,(5,25):1}
    return '\n'.join(lines)+'\n'


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rerun',action='store_true')
    args = parser.parse_args()
    if not __debug__:
        parser.error("use Python with assertions enabled")
    table,rays = read_catalog()
    names = sorted(rays,key=lambda x:(len(x),x))
    inputs = input_file(table,names)
    assert inputs == (DATA/'input.txt').read_text()
    raw = (DATA/'matches.txt').read_text()
    matches = [tuple(map(int,v.split())) for v in raw.splitlines()]
    assert matches==sorted(set(matches)) and len(matches)==368
    assert Counter(j[-1] for j in matches)=={1:344,2:16,4:8}
    if args.rerun:
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/'coincide'
            run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-Wall','-Wextra',
                 ROOT/'coincide.cpp','-o',exe],check=True)
            result = run([exe],input=inputs,text=True,capture_output=True,check=True)
            assert result.stdout==raw
    report = certificate(table,rays,names,matches)
    assert report==(DATA/'outputs.txt').read_text()
    print('\n'.join(report.splitlines()[:5]))
    print('Checked 44 rigid supports, 33 rays, 368 coincidences and 136 acyclic graphs.')


if __name__=='__main__':
    main()
