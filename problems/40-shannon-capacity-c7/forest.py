"""Check a template family given as a finite list of unions of products.

The only external inputs to a local expression are the named side codes
and their directed comparisons, the five-letter alphabet, and free blocks.
There is no reference to any placement from the search.
"""
from collections import Counter
from functools import cache
from math import comb
import json
from verify import SEED,DATA,read,check,unpack,physical,side_counts,verify_links
from renewal import WIDTH,TRIPLE,certify,scaled

def linear_product(parts):
    z={0:1}
    for t in parts:
        tmp=Counter()
        for k,a in t.items():
            for j,b in z.items():
                tmp[k+j]+=a*b
        z=tmp
    return z


class Family:
    def __init__(self,inputs,directions):
        self.labels=[]
        self.width=[]
        self.tint=[]
        self.layers=[]
        self.groups=[]
        self.shape=[]
        self.sides=inputs
        self.directions=set(map(tuple,directions))
        self.pairs=0
        self.separate=cache(self._separate)

    def _separate(self,i,j):
        if self.width[i]!=self.width[j] or i==j:
            return False
        if i>j:return self.separate(j,i)
        if {self.tint[i],self.tint[j]}=={0,1}:return True
        p,q=self.labels[i],self.labels[j]
        if p or q:
            x,u=p or (None,None)
            y,v=q or (None,None)
            if x==y=='base':
                return not (physical(SEED[u])[1]&physical(SEED[v])[0])
            if x=='outside' and self.tint[j]==0 or y=='outside' and self.tint[i]==0:
                return True
            if x=='inside' and y=='outside':return u==v or (v,u) in self.directions
            if y=='inside' and x=='outside':return u==v or (u,v) in self.directions
            return False
        if self.shape[i]!=self.shape[j]:return False
        return all(self.witness(r,s) is not None for r in self.groups[i] for s in self.groups[j])

    def witness(self,r,s):
        return next((j for j,(x,y) in enumerate(zip(r,s,strict=True)) if self.separate(x,y)),None)

    def add(self,entry):
        check(type(entry) is list and entry,'empty node')
        shape=rows=label=tint=None
        if type(entry[0]) is str:
            kind,name=entry
            label=kind,name
            if kind=='star':
                check(type(name) is int and 0<name<WIDTH and name%5==0,'free width')
                d=name
                p={d:1}
            else:
                if kind=='base':
                    check(type(name) is int and 0<=name<len(SEED),'base letter')
                    d=5
                    n=len(SEED[name])
                    tint={1:0,2:1,3:1}.get(name)
                else:
                    check(kind in ('inside','outside') and name in self.sides,'side name')
                    d=int(name.split(',')[0])*5
                    j,q=self.sides[name]
                    n=q if kind=='outside' else j-q
                check(n>0,'empty factor')
                p={0:n}
        else:
            rows=entry
            check(all(type(r) is list and r and
                      all(type(x) is int and 0<=x<len(self.width) for x in r) for r in rows),
                  'cyclic or invalid reference')
            shapes={tuple(self.width[x] for x in r) for r in rows}
            check(len(shapes)==1,'misalignment')
            shape,=shapes
            d=sum(shape)
            check(0<d<=WIDTH,'width')
            p=Counter()
            colors=set()
            for t,r in enumerate(rows):
                for s in rows[:t]:
                    check(self.witness(r,s) is not None,'missing internal witness')
                    self.pairs+=1
                p.update(linear_product(self.layers[x] for x in r))
                tags=[self.tint[x] for x in r]
                colors.add(None if None in tags else sum(tags)%2)
            if len(colors)==1:tint=colors.pop()
        self.labels.append(label)
        self.width.append(d)
        self.tint.append(tint)
        self.layers.append(dict(p))
        self.groups.append(rows)
        self.shape.append(shape)
        return len(self.width)-1

    def evaluate(self,instructions):
        check(set(instructions)=={'nodes','rows'},'expression fields')
        used=set()
        for entry in instructions['nodes']:
            i=self.add(entry)
            if self.groups[i]:
                used.update(x for r in self.groups[i] for x in r)
        rows=instructions['rows']
        check(type(rows) is list and rows and all(type(r) is list and all(
            type(x) is int and 0<=x<len(self.width) for x in r) for r in rows),'outer indices')
        used.update(x for r in rows for x in r)
        check(used==set(range(len(self.width))),'unreachable nodes')
        p=Counter()
        hist=[0]*6
        for i,r in enumerate(rows):
            check(tuple(self.width[x] for x in r)==TRIPLE*2,'outer dimensions')
            for s in rows[:i]:
                w=self.witness(r,s)
                check(w is not None,'missing outer witness')
                hist[w]+=1
            p.update(linear_product(self.layers[x] for x in r))
        check(sum(hist)==comb(len(rows),2),'pair count')
        self.root=self.add_root(rows,p)
        result=certify(p)
        return dict(width=WIDTH,rows=len(rows),nodes=self.root,internal_pairs=self.pairs,
                    histogram=hist,**result)

    def add_root(self,rows,p):
        idx=len(self.layers)
        self.labels.append(None)
        self.width.append(WIDTH)
        self.tint.append(None)
        self.layers.append(dict(p))
        self.groups.append(rows)
        self.shape.append(TRIPLE*2)
        return idx


def test(doc,inputs,directions,previous):
    check(set(doc)=={'instructions','result'},'certificate fields')
    graph=Family(inputs,directions)
    out=graph.evaluate(doc['instructions'])
    check(out==doc['result'],'template profile')
    a,b=int(out['numerator']),int(out['scale'])
    before={int(k):int(c) for k,c in previous['coefficients'].items()}
    check(scaled(before,a,b)<a**WIDTH,'rate comparison')
    return graph


def install(g,doc):
    """Attach the checked expression to the encoder and proof generator.

    Each hole also has a concrete witness, the matching power of the
    five-letter seed. It witnesses the hole type for the Lean proof.
    """
    previous={'coefficients':g.interior_coeff}
    a=test(doc,g.sides,g.links,previous)
    start=g.union([(g.gadgets[0][t],) for t in 'NAD'],(5,))
    state=[]
    for i,label in enumerate(a.labels):
        w=a.width[i]
        if label:
            op,v=label
            if op=='star':
                k=w//5
                filled=g.union([(start,)*k],(5,)*k)
                t=g.leaf('stars',str(w),w,367**k)
                check(g.inner_free.setdefault(t,filled)==filled,'hole filling')
            else:
                t=g.leaf(op,v,w,a.layers[i][0])
        else:
            rows=[tuple(state[x] for x in r) for r in a.groups[i]]
            t=g.union(rows,a.shape[i])
            if max(a.layers[i])>0:
                g.inner_changed.add(t)
        if a.tint[i] is not None:
            marked=g.neutral if a.tint[i]==0 else g.odd
            if t not in marked:
                marked.add(t)
                g.apart.cache_clear()
        check(g.widths[t]==w and g.weights[t]==sum(
            n*367**(h//5) for h,n in a.layers[i].items()),'realized node population')
        state.append(t)
    g.forest_root=state[-1]
    g.forest_rows=g.rows[g.forest_root]
    g.forest_coeff=a.layers[-1]
    g.forest_mass=g.weights[g.forest_root]
    return doc['result']


if __name__=='__main__':
    base=read(DATA/'code.json.gz')
    bank,books,ten=unpack(base)
    sizes=side_counts(bank,books,ten)
    verify_links(bank,books,base['links'])
    doc=read(DATA/'forest.json')
    test(doc,sizes,base['links'],read(DATA/'interior.json')['result'])
    print(json.dumps(doc['result'],indent=2))
