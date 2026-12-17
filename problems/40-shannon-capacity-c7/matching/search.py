#!/usr/bin/env python3
"""Resumable numerical search for policies on the fixed rows.

Only the two integer replays can certify a threshold. This script
writes human-readable proposals and never overwrites a witness.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path
import sys
import warnings

import numpy as np
from scipy.optimize import root, linprog, OptimizeWarning
from scipy.sparse import csc_matrix, vstack

from slots import inputs, prepare, codebooks, EDGE, ROOT, DEN
from raw import times

PROB = 10**42


def lookup(p, t):
    return math.fsum(n*t**(-5*q) for q, n in p.items())


def contacts(g, rows):
    """Generate precisely the pairs with no fixed witness."""
    part = [defaultdict(int) for _ in range(3)]
    groups = [0]*5
    for i, (r, b, tags) in enumerate(rows):
        groups[b] |= 1 << i
        for j, v in enumerate(r):
            part[j][v] |= 1 << i
    known = [{x: sum(m for y, m in col.items() if g.gap(x,y)) for x in col}
             for col in part]
    related = [sum(m for b, m in enumerate(groups)
                   if a == b or (min(a,b),max(a,b)) in EDGE) for a in range(5)]
    for i, (r, b, tags) in enumerate(rows):
        pending = related[b] & ((1 << i)-1)
        for j, v in enumerate(r):
            pending &= ~known[j][v]
        while pending:
            bit = pending & -pending
            pending -= bit
            yield i, bit.bit_length()-1


class Classes:
    def __init__(self, rows):
        self.ident = {(i, j): (i, j) for i, (_, _, tags) in enumerate(rows)
                      for j in range(len(tags))}

    def label(self, x):
        y = x
        while self.ident[y] != y:
            y = self.ident[y]
        while self.ident[x] != x:
            self.ident[x], x = y, self.ident[x]
        return y

    def join(self, x, y):
        a, b = self.label(x), self.label(y)
        self.ident[max(a,b)] = min(a,b)

    def groups(self):
        ans = defaultdict(list)
        for x in self.ident:
            ans[self.label(x)].append(x)
        return [ans[k] for k in sorted(ans)]


class Rows:
    def __init__(self, doc, ready, changes, initial):
        _, _, self.frames, g, marks, self.sides = ready
        self.layout = dict(doc['scheme']['rows'])
        self.doc = doc
        self.left = []
        self.right = []
        change = {(s, x): y for s, x, y in changes}
        for i, cells in enumerate(doc['blocks']):
            for _, row, order in cells:
                tags = tuple((s, *marks[row[s]]) for s in order)
                self.left.append((row,i,tags))
                r = tuple(change.get((s,x), x) for s,x in enumerate(row))
                tags = tuple((s, *marks[x]) for s,x in enumerate(r) if marks[x] is not None)
                self.right.append((r,i,tags))
        # On the left the schedule must agree through the first
        # different role. On the right the witnessing slot is enough.
        left, right = Classes(self.left), Classes(self.right)
        for i, k in contacts(g, self.left):
            for j, (a,b) in enumerate(zip(self.left[i][2], self.left[k][2])):
                assert a[:2] == b[:2]
                left.join((i,j), (k,j))
                if a != b:
                    break
            else:
                raise ValueError('missing left witness')
        for i, k in contacts(g, self.right):
            p, q = self.right[i][2], self.right[k][2]
            (j,l), = [(j,l) for j,a in enumerate(p) for l,b in enumerate(q)
                      if a[:2] == b[:2] and a[2] != b[2]]
            right.join((i,j), (k,l))
        self.left_classes = left.groups()
        self.classes = right.groups()
        self.code = [[None]*len(s) for _,_,s in self.right]
        self.width = []
        self.start = []
        for c, mem in enumerate(self.classes):
            k, = {self.right[i][2][j][1] for i,j in mem}
            self.width.append(k)
            ident, = {initial['tags'][i][j] for i,j in mem}
            self.start.append(initial['policies'][ident])
            for i, j in mem:
                self.code[i][j] = c
        self.colours = [[k for s,k,a in tags] for _,_,tags in self.left]
        self.leftpoly, self.rightpoly = (
            [times(*(g.value[v] for v in row)) for row, _, _ in side]
            for side in (self.left, self.right))
        self.singleton = codebooks(doc, self.frames, self.sides,
                                   {(k,) for k in range(1,19) if k!=10} |
                                   {(-k,) for k in range(1,10)})
        self.words = {int(k): ['ZVAB' if w == 'NVAB' else w for w in v]
                      for k,v in doc['auxiliary']['rowsets'].items()}
        self.labels = sorted(doc['auxiliary']['atoms'])
        self.ind = {v:i for i,v in enumerate(self.labels)}
        print('components',len(self.left_classes),len(self.classes),flush=True)

    def change(self, t, colours, x, u, start, cutoff):
        """Split a width where the relative rewards of Q and P differ."""
        model = Model(self,t,colours,start)
        score,b,d,v,l,r = model.measure(x,u)
        out = [row[:] for row in colours]
        for mem in self.left_classes:
            k, = {self.left[i][2][j][1] for i,j in mem}
            w = np.zeros(2)
            for i,j in mem:
                _,block,tags = self.left[i]
                q = lookup(self.leftpoly[i],t)*r[self.layout[block]]
                for l,(_,k1,a1) in enumerate(tags):
                    if l != j:
                        q *= u[2*colours[i][l]-2+a1]
                w[tags[j][2]] += q
            if cutoff is None:
                cut = x[2*k-1]/x[2*k-2]
            else:
                cut = cutoff
            for i,j in mem:
                out[i][j] = k+9*int(w[1]>cut*w[0])
        return out

class Monomials:
    """Value and partial derivatives with respect to logarithmic prices."""
    def __init__(self, n, size, terms):
        keys, weights, powers, pos, val = [], [], [], [], []
        for k,y,vars in terms:
            if not y:
                continue
            for j in vars:
                pos.append(k*n+j)
                val.append(len(keys))
            keys.append(k)
            weights.append(y)
            powers.append(vars)
        self.n, self.size = n, size
        self.keys = np.asarray(keys,dtype=int)
        self.weights = np.asarray(weights,dtype=float)
        self.columns = [np.asarray([w[j] if j<len(w) else n for w in powers],dtype=int)
                        for j in range(max(map(len,powers)))]
        self.pos, self.val = np.asarray(pos,dtype=int), np.asarray(val,dtype=int)

    def values(self,x):
        data = self.weights
        prices = np.append(x,1.)
        for ix in self.columns:
            data = data*prices[ix]
        return data

    def pair(self,x):
        data = self.values(x)
        f = np.bincount(self.keys, data, minlength=self.size)
        j = np.bincount(self.pos,data[self.val],minlength=self.size*self.n)
        return f,j.reshape(self.size,self.n)


def function(rows, t):
    return np.array([[[lookup(rows.frames[k][1][a][j],t)
                       +lookup(rows.frames[k][1][a][j+2],t) for a in rows.labels]
                       for k in range(1,10)] for j in (1,0)])


def phys(k):
    return (k-1)%9+1


def profiles(rows, t, menu):
    result = {}
    weights = function(rows,t)
    for actions in menu:
        for n, j, *b in actions:
            w = tuple(b) if len(b)==1 else tuple(map(phys,b))
            if w in result:
                continue
            if len(w)==1:
                result[w] = {r:lookup(p,t) for r,p in rows.singleton[w].items()}
            else:
                parts = list(product((0,1), repeat=len(w)))
                table = np.zeros((2,)*len(w))
                for word in rows.words[len(w)]:
                    f = 1.
                    for i,(k,s) in enumerate(zip(w,word)):
                        f = np.multiply.outer(f,weights[:,k-1,rows.ind[s]])
                    table += f
                result[w] = {r:table[r] for r in parts if table[r]}
    return result


class Model:
    def __init__(self, rows,t,colours,menu):
        self.t, self.rows, self.menu = t,rows,menu
        self.m = max(max(a,default=0) for a in colours)
        self.dim = self.m*2
        self.pp = [lookup(p,t) for p in rows.rightpoly]
        index, options, self.ids = {}, [], []
        for items in menu:
            key = tuple(map(tuple,items))
            if key not in index:
                index[key] = len(options)
                options.append(items)
            self.ids.append(index[key])
        terms = profiles(rows,t,options)
        def compute():
            for g,actions in enumerate(options):
                for n,j,*b in actions:
                    w = tuple(b) if len(b)==1 else tuple(map(phys,b))
                    for roles,v in terms[w].items():
                        yield (2*g+roles[j], v*(n/PROB),
                               [2*b[i]-2+a for i,a in enumerate(roles) if i!=j])
        size = 2*len(options)
        self.actions = Monomials(self.dim,size,compute())
        def make(source, side):
            out = defaultdict(float)
            for i,(_,b,tags) in enumerate(source):
                if side:
                    key = b,tuple(2*self.ids[rows.code[i][j]]+a
                                  for j,(_,k,a) in enumerate(tags))
                    out[key] += self.pp[i]
                else:
                    key = rows.layout[b],tuple(2*colours[i][j]-2+a
                                               for j,(_,k,a) in enumerate(tags))
                    out[key] += lookup(rows.leftpoly[i],t)
            return [(g,amt,z) for (g,z),amt in out.items()]
        self.right = Monomials(size,5,make(rows.right,True))
        self.left = Monomials(self.dim,5,make(rows.left,False))

    def measure(self,x,u):
        v,J = self.actions.pair(x)
        r,K = self.right.pair(v)
        l,A = self.left.pair(u)
        score = l@r
        b = r@A/score
        d = ((l@K)/np.where(v>0,v,1))@J/score
        return score,b,d,v,l,r

    def solve(self,x,u):
        def eq(z):
            p,q = np.exp(z).reshape((2,-1))
            rate,b,d,*_ = self.measure(p,q)
            a = b[::2]+b[1::2]
            return np.r_[np.log(d/b),np.log(p*q*a.repeat(2)/b)]
        h = root(eq,np.log(np.r_[x,u]),tol=1e-11)
        diff = np.max(np.abs(h.fun))
        if not diff<1e-8:
            raise ArithmeticError((diff,h.message))
        v,w = np.exp(h.x).reshape((2,-1))
        return v,w,self.measure(v,w)[0]

    def gradient(self,x,u):
        score,b,d,v,l,r = self.measure(x,u)
        cost = np.zeros((len(self.rows.classes),2))
        for i, (_,a,tags) in enumerate(self.rows.right):
            for j,(_,k,r) in enumerate(tags):
                f = l[a]*self.pp[i]/score
                if len(tags)==2:
                    g = self.ids[self.rows.code[i][1-j]]
                    f *= v[2*g+tags[1-j][2]]
                cost[self.rows.code[i][j],r] += f
        return cost,b[::2]+b[1::2]

def alternatives(model, x, k):
    """Evaluate all lists with distinguished physical width k."""
    rows,m,t = model.rows,model.m,model.t
    f = function(rows,t)
    h = np.arange(m)%9
    price = np.einsum('ijk,ji->jk',f[:,h,:],x.reshape(m,2))
    pay, lists, shapes = [], [], []
    for b in (-k,k,k+9):
        if b == 10:
            continue
        side = rows.singleton[b,]
        pay.append([lookup(side.get((a,),{}),t) for a in range(2)])
        lists.append((0,b))
        shapes.append([0]*m)
    for d in (2,3,4):
        coords = np.indices((m,)*(d-1)).reshape(d-1,-1).T
        counts = np.zeros((len(coords),m),dtype=int)
        for col in coords.T:
            counts[np.arange(len(coords)),col] += 1
        for j in range(d):
            out = np.zeros((2,)+(m,)*(d-1))
            for row in rows.words[d]:
                v = f[:,k-1,rows.ind[row[j]]]
                for i,s in enumerate(row):
                    if i != j:
                        v = np.multiply.outer(v,price[:,rows.ind[s]])
                out += v
            pay.extend(out.reshape(2,-1).T)
            shapes.extend(counts)
            for word in (coords+1).tolist():
                word.insert(j,k)
                lists.append((j,*word))
    return lists,np.array(pay),np.array(shapes,dtype=float)


def select(model,x,u,keep):
    """Solve the linearized price and width problem, then rebalance."""
    costs, budget = model.gradient(x,u)
    n,m = costs.shape[0],model.m
    rows = model.rows
    chosen, delta, shape, amount = [],[],[],[]
    for k in sorted(set(rows.width)):
        cands, scores, mult = alternatives(model,x,k)
        ix = {code:i for i,code in enumerate(cands)}
        lengths = mult.sum(axis=1)
        for c in (j for j,w in enumerate(rows.width) if w==k):
            val = scores@costs[c]
            known = model.menu[c]
            old = math.fsum(val[ix[j,*w]]*(p/PROB) for p,j,*w in known)
            indices = set(np.argpartition(-val,keep)[:keep])
            indices.update(i for i in range(2+(k>1)))
            for p,j,*w in known:
                indices.add(ix[j,*w])
                if m==18 and len(w)>1:
                    # A new colour can start with a copy of any
                    # previous physical assignment of the other entries.
                    domains = [(a,) if l==j else (phys(a),phys(a)+9) for l,a in enumerate(w)]
                    for b in product(*domains):
                        indices.add(ix[j,*b])
            for tilt in (-.005,-.001,.001,.005):
                order = val*(1+tilt*lengths)
                indices.update(np.argpartition(-order,4)[:4])
            for a in sorted(indices):
                chosen.append((c,cands[a]))
                delta.append(val[a]-old)
                amount.append(val[a])
                shape.append(mult[a])
    A = csc_matrix((np.ones(len(chosen)),([c for c,_ in chosen],range(len(chosen)))),
                   shape=(n,len(chosen)))
    D = (np.asarray(shape).T*np.asarray(amount))*1000
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',category=OptimizeWarning,message='Unrecognized options.*')
        opt = linprog(-np.array(delta)*1e10,
                      A_eq=vstack([A,D],format='csc'),
                      b_eq=np.r_[np.ones(n),1000*budget],
                      method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-9,
                                               'dual_feasibility_tolerance':1e-8})
    if not opt.success:
        raise ArithmeticError(opt.message)
    actions = [[] for _ in range(n)]
    for p,(c,act) in zip(opt.x,chosen):
        if p>1e-10:
            actions[c].append([round(float(p)*1e15)*10**27,*act])
    for row in actions:
        largest = max(row)
        largest[0] += PROB-sum(a[0] for a in row)
        assert min(a[0] for a in row)>0
        row.sort()
    print('linear estimate',-opt.fun/1e10,'columns',len(chosen),flush=True)
    return actions,opt.eqlin.marginals[-m:]*1e-7


def record(rows, menu, colours, t, x, u):
    uniq = sorted(set(tuple(map(tuple,row)) for row in menu))
    labels = [uniq.index(tuple(map(tuple,row))) for row in menu]
    n = round(t*1e12)*10**18
    return dict(numerator=n,
                x=[round(float(a)*1e15)*10**15 for a in x],
                u=[round(float(a)*1e15)*10**15 for a in u],
                policies=uniq,
                tags=[[labels[j] for j in cs] for cs in rows.code],
                left=colours)


def save(file, obj):
    if file.exists():
        raise FileExistsError(file)
    draft = file.with_suffix('.temp')
    draft.write_text(json.dumps(obj,separators=(',',':'))+'\n')
    draft.replace(file)


def iterate(rows, base, directory, groups, count, keep, cutoff=None):
    t = base['numerator']/DEN
    x,u = (np.array(base[k],dtype=float)/float(DEN) for k in ('x','u'))
    menu = rows.start
    colours = rows.colours
    if groups==2:
        colours = rows.change(t,colours,x,u,menu,cutoff)
        x,u = np.tile(x,2),np.tile(u,2)
    for step in range(count):
        path = directory/('round-%03d.json'%step)
        if path.exists():
            last = json.loads(path.read_bytes())
            menu = last['policy']
            x,u = [np.array(last[k]) for k in ('x','u')]
            score = last['score']
            tilt = np.array(last['tilt'])
        else:
            old = Model(rows,t,colours,menu)
            for _ in range(3):
                _,b,*_ = old.measure(x,u)
                x = b/((b[::2]+b[1::2]).repeat(2)*u)
            pn,h = select(old,x,u,keep)
            result = Model(rows,t,colours,pn)
            v,w,score = result.solve(x,u)
            tilt = h+np.log(x/v)[::2]
            x,u,menu = v,w,pn
            save(path,dict(policy=pn,x=x.tolist(),u=u.tolist(),
                           tilt=tilt.tolist(),score=float(score)))
        print(step,'surplus',score-1,'estimate',t+(score-1)/89,
              'largest price change',np.max(abs(tilt)),flush=True)
        if step+1 == count or np.max(abs(tilt))<1e-10:
            break
        x *= np.exp(tilt.repeat(2))
        u /= np.exp(tilt.repeat(2))
    witness = directory/('proposal-%03d.json'%step)
    if witness.exists():
        return
    q = t
    for _ in range(4):
        q += (score-1)/89
        x,u,score = Model(rows,q,colours,menu).solve(x,u)
    threshold = (math.floor(q*1e12)-2)/1e12
    x,u,score = Model(rows,threshold,colours,menu).solve(x,u)
    print('proposal',threshold,'slack estimate',score-1,flush=True)
    save(witness,record(rows,menu,colours,threshold,x,u))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--groups',type=int,choices=(1,2),default=2)
    p.add_argument('--rounds',type=int,default=4)
    p.add_argument('--keep',type=int,default=25)
    p.add_argument('--cutoff',type=float)
    opts = p.parse_args()
    if opts.rounds<1 or not 1<=opts.keep<=1000:
        p.error('invalid step or column count')
    out = opts.output
    out.mkdir(parents=True,exist_ok=True)
    base, edits = [(ROOT/name).read_bytes() for name in ('slots-plan.json','slots.json')]
    mark = sha256(base+edits+Path(__file__).read_bytes()).hexdigest()
    stamp = [mark,opts.groups,opts.keep,opts.cutoff]
    state = out/'parameters.json'
    if state.exists():
        if json.loads(state.read_bytes())!=stamp:
            p.error('new parameters require a new output directory')
    else:
        save(state,stamp)
    if (out/('proposal-%03d.json'%(opts.rounds-1))).exists():
        print('completed proposal exists')
        return
    doc = inputs()
    plan = json.loads(base)
    rows = Rows(doc,prepare(doc,True),json.loads(edits),plan)
    iterate(rows,plan,out,opts.groups,opts.rounds,opts.keep,opts.cutoff)


if __name__=='__main__':
    main()
