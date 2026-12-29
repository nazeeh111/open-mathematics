"""Pentagonal disk certificates and the 1601-site example.

The disk and its triangle routings use the labels of the companion paper
on five-connected polytopes.  The rim paths on sites are new here.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
import sys
from chain import step
from layers import (exterior,check_boundary,check_mesh,sorted_tuple as edge,
                    layer_order,middle_arcs,circle_edges,grouped_order)

alphabet = '0123456789abcdefghijklmn'
rim = 'dmi94'
z = '3'
star = '017a6'
fan = 'BFLKE'
here = Path(__file__).resolve().parent


def data():
    lines = (here/'patch.txt').read_text().splitlines()
    F = {item[0]:item[2:] for item in lines[0].split()}
    site_paths = {s:(u,v) for s,u,v in (line.split() for line in lines[1:11])}
    return F,site_paths,[line.split() for line in lines[11:]]


def test():
    F,site_paths,routes = data()
    sides = Counter(e for t in F.values() for e in combinations(t,2))
    assert len(F)==len(set(F.values()))==41 and len(sides)==64
    assert set(''.join(F.values()))==set(alphabet)
    assert all(t==''.join(sorted(set(t))) and len(t)==3 for t in F.values())
    assert {e for e,n in sides.items() if n==1}==circle_edges(rim)
    assert set(sides.values())=={1,2}
    assert {e for e in sides if set(e)<=set(rim)}==circle_edges(rim)
    for a in alphabet:
        adj = defaultdict(set)
        for t in F.values():
            if a in t:
                x,y = set(t)-{a}
                adj[x].add(y);adj[y].add(x)
        seen = [next(iter(adj))]
        for v in seen:
            seen.extend(w for w in adj[v] if w not in seen)
        assert set(seen)==set(adj)
        assert sum(len(s)==1 for s in adj.values())==2*int(a in rim)
    for j,t in enumerate(fan):
        assert set(F[t])=={z,star[j],star[(j+1)%5]}
    assert len(site_paths)==10
    for i,j in combinations(range(5),2):
        p = site_paths[str(i)+str(j)]
        assert len(set(p))==2
        for w in p:
            assert w[0]==rim[i] and w[-1]==rim[j]
            assert len(set(w))==len(w)==21 and set(w[1:-1])==set(alphabet)-set(rim)
            assert all(edge(a,b) in sides for a,b in zip(w,w[1:]))
            for l,t in enumerate(star):
                x,y=sorted((w.index(star[l-1]),w.index(star[(l+1)%5])))
                assert x<w.index(t)<y or x<w.index(z)<y
    print("rim paths",2*len(site_paths),"tests on spokes",10*len(site_paths))

    expected = {a+b for a,b in combinations('01234',2)}
    for a,b,c,d in combinations('01234',4):
        expected.update((a+b+'/'+c+d,a+d+'/'+b+c))
    success = defaultdict(set)
    special = False
    for request,omit,words in routes:
        assert request in expected
        paths = words.split('|')
        w = ''.join(paths)
        missing = ({t for t in F if '7' in F[t]} if omit=='*'
                   else set() if omit=='-' else {omit})
        assert len(set(w))==len(w) and set(w)==set(F)-missing
        pairs = request.split('/')
        assert len(paths)==len(pairs)
        for pair,path in zip(pairs,paths):
            for j,label in zip(map(int,pair),(path[0],path[-1])):
                assert {rim[j],rim[(j+1)%5]} <= set(F[label])
            assert all(len(set(F[a])&set(F[b]))==2 for a,b in zip(path,path[1:]))
        if omit=='*':
            assert request=='01' and len(missing)==5
            special = True
        else:
            assert omit=='-' or omit in fan
            success[request].add(omit)
    assert special and set(success)==expected
    for skip in success.values():
        assert '-' in skip or all({a,b}&skip for a,b in zip(fan,fan[1:]+fan[:1]))
    print("triangle routes",len(routes),"requests",len(success),"apex route",special)


def large(filename):
    D=json.loads(Path(filename).read_text())
    F,paths,_=data()
    p=D['apex']
    T=[tuple(t) for t in D['cycle']]
    P=[tuple(q)+(1,) for q in D['vertices']]
    patches=D['patches']
    assert len(P)==1601 and len(T)==3270 and len(patches)==78
    boundary=exterior(T)
    assert boundary=={edge(*(m[alphabet.index(v)] for v in t))
                      for m in patches for t in F.values()}
    check_boundary(P,boundary)
    check_mesh(P,T,boundary)
    assert len(set(T[-1])&set(T[0]))==3
    cone={edge(p,*t) for t in boundary if p not in t}
    active=cone.copy()
    groups=[]
    unmarked=cone.copy()
    for pair in D['flips']:
        u,v=map(tuple,pair)
        W=edge(*(set(u)|set(v)))
        parts=step(P,{u,v},W,tuple(sorted(set(u)^set(v))))
        assert {u,v}<=unmarked
        unmarked-={u,v}
        active-={u,v}
        active|=parts
        groups.append(sorted(parts))
    assert len(groups)==77 and active==set(T)
    groups.extend([t] for t in sorted(unmarked))

    base=list(map(int,(here/'base-cycle.txt').read_text().split()))
    assert sorted(base)==list(range(197))
    hubs={}
    for i,m in enumerate(patches):
        assert len(set(m))==24
        hubs[119+i]=[m[alphabet.index(s)] for s in rim]
    assert set().union(*hubs.values())==set(range(119))
    adj=set().union(*(circle_edges(e) for e in hubs.values()))
    adj.update(edge(h,v) for h in hubs for v in hubs[h])
    assert circle_edges(base)<=adj
    eqs=[]
    for bit in range(2):
        C=[]
        for j,h in enumerate(base):
            if h<119:
                C.append(h)
            else:
                r=hubs[h]
                a=r.index(base[j-1]);b=r.index(base[(j+1)%len(base)])
                key=str(min(a,b))+str(max(a,b))
                word=paths[key][bit]
                for v in (word[1:-1] if a<b else word[-2:0:-1]):
                    C.append(patches[h-119][alphabet.index(v)])
        assert sorted(C)==list(range(1601))
        assert not middle_arcs(T,boundary,C)
        L=layer_order(P,T,C)
        assert L and len(L['flips'])==3270
        assert grouped_order(P,groups,C)
        eqs.append(C)
    assert circle_edges(eqs[0])!=circle_edges(eqs[1])
    print('sites',len(P),'facets',len(boundary),'cells',len(T),'spatial flips',len(D['flips']))
    print('base cycle',len(base),'equators replayed',len(eqs),'including grouped orders')
    return eqs


if __name__=='__main__':
    test()
    if len(sys.argv)>1:
        large(sys.argv[1])
