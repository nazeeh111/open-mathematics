"""One complete physical packing using all ten common boxes and enlarged arrays.

The two residue products have shapes 1 by 3 and 3 by 1. At one count below
the area floor, the same extra a by b box is available in both projections.
This lets the replay test the lattice replacement in a single complete path.
"""
from math import gcd
from types import SimpleNamespace
from unittest.mock import patch

import lattice_pairs
from lattice_pairs import StablePair, basis
from array_boxes import ArrayBox, Reader
from cyclic import Grid, verify_grids
from uniform_walls import UNIFORM, classify
from paired import _List
from large import Plan, Step, x, y, inverse, reduced
from panel_replay import Sweep, dims, realize
from audit_pumping import _CheckOutput


class OrderedList(_List):
    # Remember the two children in the order of the cutting identities.
    def __init__(self,rects,sign):
        super().__init__(rects,sign)
        self.keys={p:(i,) for i,p in enumerate(self.original)}
    def _put(self,p,first,second):
        self.keys[first] = self.keys[p]+(0,)
        self.keys[second] = self.keys[p]+(1,)
        return super()._put(p,first,second)


class Emitter(Plan):
    def __init__(self, W,H,a,b):
        self.W,self.H,self.a,self.b = W,H,a,b
        self.first = self.state = x(W)+y(H)
        self.last = y(H)+x(W)
        self.items=[]
        self.events=[]

    def add(self, owners, u, v, z=None, eps=None):
        if u is None:
            assert v is None
            return
        self.events.append((u,v,z,eps))
        first, last = owners
        P,Q = first.pop(u),last.pop(v)
        if z is not None:
            if eps == 1:
                P += x(u.w)+y(u.h)
            else:
                Q += x(v.w)+y(v.h)
            w,h = z.width,z.height
            assert z.waste == u.w*u.h == v.w*v.h
        else:
            assert (u.w,u.h) == (v.w,v.h)
            w,h = u.w,u.h
        g = self._lift(P,Q)
        V = self._lift(first.global_word(),last.global_word())+self.last
        p = self.a*self.b
        t = Step(self.state,V,g,w%p,h%p)
        assert t.valid(self.a,self.b,110000,110000)
        self.items.append((t,z))
        self.state = V


def reserve(owners, a, b, side, emitter):
    # Two excess rectangles are issued before the ten paired squares.
    rights, tops = [], []
    for owner in owners:
        body,right = owner.right(owner.original[1],a-5*side)
        body,top = owner.top(body,b-2*side)
        rights.append(right)
        tops.append(top)
        for _ in range(5):
            body,col = owner.right(body,side)
            owner.top(col,side)
        assert body is None
    emitter.add(owners,*rights)
    emitter.add(owners,*tops)
    # As in the stable dissection, region zero is the old input. Each
    # square retains its actual location and its commutator prefix.
    for owner in owners:
        assert len(owner.items)==11
        assert all((r.w,r.h)==(side,side) for r in owner.items[1:])
        owner.original = tuple(owner.items)


def reschedule(data,owners,weight=1):
    # Preopening a finite list of disjoint cuts preserves both products.
    # Any next factor can be issued, so choose short conjugators for replay.
    out=Emitter(data.W,data.H,data.a,data.b)
    todo=list(data.events)
    for i,owner in enumerate(owners):
        owner.items=sorted((t[i] for t in todo),key=owner.keys.get)
    while todo:
        scores={}
        for owner,m in zip(owners,(data.a,data.b)):
            prefix=()
            for k,p in enumerate(owner.items):
                length=len(reduced(prefix+p.prefix,m))
                rest=prefix+sum((q.term() for q in owner.items[k+1:]),())
                scores[p]=length*100+weight*len(reduced(rest,m))
                prefix=reduced(prefix+p.term(),m)
        nextrow=min(todo,key=lambda t:scores[t[0]]+scores[t[1]])
        out.add(owners,*nextrow)
        todo.remove(nextrow)
    assert out.state==out.last
    return out


def program(weight=200):
    D,a,b = 8,1200004,1200015
    p = a*b
    assert gcd(a,b)==1
    W = 2*UNIFORM*p + 1+a*(2*pow(a,-1,b)%b)
    H = UNIFORM*p + 3+a*(-2*pow(a,-1,b)%b)
    assert (W%a,H%a,W%b,H%b) == (1,3,3,1)
    n = (W*H-3)//p-1
    assert classify(W,H,a,b,n)
    data = basis(a,b,D)
    assert data.d == (2,5) and data.lift(1)==(3,-1) and data.lift(3)==(4,-1)
    owners = tuple(OrderedList([r,(a,b)],()) for r in ((1,3),(3,1)))
    emitter = Emitter(W,H,a,b)
    reserve(owners,a,b,30000*D,emitter)

    class TestPair(StablePair):
        def emit(self,u,v,array=None):
            emitter.add(self.ledgers,u,v,array,self.base.eps)

    # Only the two initial lists are supplied by the test. The same cuts
    # and arrays as the stand-alone dissection use the original prefixes.
    with patch.object(lattice_pairs,"_List",side_effect=owners):
        t = TestPair(data,(1,3),(3,1))
    assert t.next_box == 11 and emitter.state == emitter.last
    assert sum(z.waste if z else step.c*step.d for step,z in emitter.items) == p+3
    return reschedule(emitter,owners,weight),n


def literal_draw(z,out,X,Y):
    """Issue the printed cyclic array, checking its ranks against literal grids."""
    plan = out.plan
    a,b = plan.a,plan.b
    p = a*b
    w,h = z.width,z.height
    assert not out.turned
    out.rectangle(X,Y,p+w,p)
    out.rectangle(X+p+w,Y,p,p+h)
    out.rectangle(X+p,Y+p+h,p+w,p)
    out.rectangle(X,Y+p,p,p+h)
    X,Y = X+p,Y+p
    length = z.R+z.T
    assert length <= 7  # Only the small arrays of this particular example.
    grids = []
    for i in range(length):
        for j in range(length):
            letter = (i+j)%length
            grids.append((letter>=z.T,j,letter,z.grid_at(i,j,a,b)))
    n,r = divmod(z.area_covered,p)
    assert not r and verify_grids(w,h,a,b,n,[g for _,_,_,g in grids])
    reader = Reader(plan.W,plan.H,a,b,n,[ArrayBox(X,Y,z)])
    rank = 0
    levels = {0,h}
    for _,_,_,g in sorted(grids):
        x,y = g.x+X,g.y+Y
        out.grids.append(Grid(x,y,g.w,g.h,g.columns,g.rows))
        assert reader.tile_at(rank) == (x,y,g.w,g.h)
        rank += g.columns*g.rows
        last = (x+g.w*(g.columns-1),y+g.h*(g.rows-1),g.w,g.h)
        assert reader.tile_at(rank-1) == last
        levels.update((g.y,g.y+g.h*g.rows))
    assert rank == n
    levels = sorted(levels)
    empty = 0
    for y0,y1 in zip(levels,levels[1:]):
        occupied = sorted((g.x,g.x+g.w*g.columns) for _,_,_,g in grids
                          if g.y<=y0<g.y+g.h*g.rows)
        x = 0
        for lo,hi in occupied+[(w,w)]:
            assert x<=lo
            if x<lo:
                out.holes.append((X+x,Y+y0,lo-x,y1-y0))
                empty += (lo-x)*(y1-y0)
            x=hi
    assert empty == z.waste


def enlarged(sweep,t,z):
    p = sweep.p
    assert sweep.path[2:-2] == realize(t.before,p)
    prefix = t.g+x(t.c)+y(t.d)
    tail = inverse(prefix)+t.before
    for i,(axis,r) in enumerate(prefix,2):
        pair = realize(((axis,r),(axis,-r)),p)
        sweep.borrow(i,axis,sum(length for _,length in pair))
        sweep.path[i:i+1] = pair
    i = 2+len(t.g)
    U,V = z.width-t.c,z.height-t.d
    if U:
        sweep.borrow(i,0,U)
        assert sweep.path[i:i+2] == [(0,U),(0,2*p+t.c)]
        sweep.path[i:i+2] = [(0,2*p+z.width)]
    if V:
        sweep.borrow(i+2,1,V)
        assert sweep.path[i+1:i+3] == [(1,2*p+t.d),(1,V)]
        sweep.path[i+1:i+3] = [(1,2*p+z.height)]
    assert sweep.path[i:i+2] == [(0,2*p+z.width),(1,2*p+z.height)]
    literal_draw(z,sweep.out,*sweep.origin(i))
    sweep.path[i:i+2] = [(1,V),(1,2*p+t.d),(0,2*p+t.c),(0,U)]
    sweep.release(i+3)
    sweep.release(i)
    sweep.rewrite(t.g+y(t.d)+x(t.c)+tail,t.after)


def audit():
    program_data,n = program()
    e = program_data
    a,b,W,H = e.a,e.b,e.W,e.H
    p = a*b
    z = [val for _,val in e.items if val is not None]
    print("normalized",W,H,a,b,"target",n,"loss",p+3,flush=True)
    print("ten common boxes, transitions",len(e.items),"arrays",len(z),"oversize",
          sum(max(g.width,g.height)>=p for g in z),"max conjugator",
          max(len(t.g) for t,_ in e.items),flush=True)
    plan = SimpleNamespace(W=W,H=H,a=a,b=b,k=p+3,state_limit=110000,conjugator_limit=110000)
    out = _CheckOutput(plan)
    w,h = dims(realize(e.first,p))
    sweep = Sweep(out,0,0,W-w,H-h,e.first)
    for i,(t,local) in enumerate(e.items):
        assert sweep.path[2:-2] == realize(t.before,p)
        if local is None:
            sweep.step(t)
        else:
            enlarged(sweep,t,local)
        assert dims(sweep.path)==(W,H)
        assert sweep.path[2:-2] == realize(t.after,p)
        if i%8==7:
            print("transition",i+1,"checked boxes",len(out.grids),flush=True)
    sweep.trim()
    assert all(axis==1 or length==0 for axis,length in sweep.path[:3])
    assert all(axis==0 or length==0 for axis,length in sweep.path[3:])
    assert dims(sweep.path)==(W,H)
    out.verify()
    literal = sum((item.R+item.T)**2 for item in z)
    print("literal cyclic grids",literal,"checked end ranks",2*literal,flush=True)
    assert out.grids.covered == p*n
    assert out.holes.covered == p+3
    print("complete sweep",len(out.grids),"grids",len(out.holes),"holes, count",n,flush=True)


if __name__=="__main__":
    audit()
