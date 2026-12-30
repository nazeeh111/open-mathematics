"""Compare the affine records with the width construction and sweep real layouts.

Run python3 -B audit_polygon_layouts.py with width_threshold.py and cyclic.py
from the width article on PYTHONPATH. No third-party modules are needed.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from polygon_layouts import Layout
from width_threshold import Plan, threshold


def plan(beta, s, d, nu=0):
    a = beta*s+1
    return Plan(beta,s,d,threshold(beta,s)+nu*a,False,a,d*a+1)


def grids(p):
    for slot in range(p.slots):
        g = p.grid_at(slot)
        if g:
            yield g.x, g.y, g.w, g.h, g.columns, g.rows


def grid_tiles(p):
    for x,y,w,h,n,m in grids(p):
        for i,j in product(range(n),range(m)):
            yield ('H' if w == p.b else 'V', x+i*w, y+j*h)


def record_boxes(rec):
    """Derive the precise grid bounds from the coefficient lists."""
    x, y = rec.x.coeffs, rec.y.coeffs
    assert x[-1] == y[-2] == 0 and x[-2] > 0 and y[-1] != 0
    width, height = x[-2], abs(y[-1])
    assert [g.coeffs[-2:] for g in rec.inequalities] == [
        (width,0),(-width,0),(0,-1)]
    for pre in product(*(range(a,b+1) for a,b in rec.bounds[:-2])):
        assert all(v.coeffs[-2:]==(0,0) for v in rec.stage)
        if not all(v(*pre,0,0)>=0 for v in rec.stage):
            continue
        lo,hi = rec.bounds[-2]
        bottom,top = rec.bounds[-1]
        for g in rec.inequalities:
            b = g(*pre,0,0)
            if g.coeffs[-1]:
                top = min(b,top)
            elif g.coeffs[-2]>0:
                lo = max(lo,-(b//width))
            else:
                hi = min(hi,b//width)
        if hi < lo or top < bottom:
            continue
        for t,j in product((lo,hi),(bottom,top)):
            assert rec.at(*pre,t,j) is not None
        for t,j in ((lo-1,bottom),(hi+1,bottom),(lo,bottom-1),(lo,top+1)):
            assert rec.at(*pre,t,j) is None
        yield (rec.x(*pre,lo,bottom), min(rec.y(*pre,lo,bottom),rec.y(*pre,lo,top)),
               width, height, hi-lo+1, top-bottom+1)


def boxes(tally):
    for beta,s,offset,nu in product(range(2,12),range(1,6),(0,3),(0,5)):
        K=(beta-1)//2
        d = (beta-1)*s+1+offset
        a = Layout(K,s,d,nu,not beta%2)
        p = plan(a.beta,s,d,nu)
        assert (p.W,p.H,p.count)==(a.W,a.H,a.count)
        assert p.W*p.H-p.a*p.b*p.count==p.a*p.h-1
        expected = sorted(grids(p))
        assert sum(n*m for x,y,w,h,n,m in expected)==a.count
        caps=(((2,8+30*K*s),(3,8+45*min(K,s)),(4,53)) if beta%2 else
              ((2,8+20*(a.h-1)),(3,8+66*min(K+1,s+1)),(4,74)))
        for e,cap in caps:
            recs = list(a.terms(e))
            assert all(len(rec.names)<=e for rec in recs)
            assert len(recs)<=cap
            actual = sorted(box for rec in recs for box in record_boxes(rec))
            assert actual==expected
            tally['grid_comparisons']+=len(expected)
            tally['record_lists']+=1
        if a.count<=10000:
            anchors = set(grid_tiles(p))
            assert len(anchors)==a.count
            for e in (2,3,4):
                anchors2 = [v for rec in a.terms(e) for v in rec.expand()]
                assert len(anchors2)==a.count and set(anchors2)==anchors
                tally['expanded_anchors']+=len(anchors2)
        tally['boards']+=1


def spins(p, anchors):
    """Locate disjoint (2b-1)-square pinwheels and return local reflections."""
    K, a, b = (p.beta-1)//2, p.a, p.b
    out = []
    for z,side in product(range(p.s), (1,2)):
        i = 2*K*z+side
        Y = (a*i+z)*b
        y = (K-1)*b+(K*p.s-K*z)*a
        if side==1:
            y = p.H-y-(2*b-1)
        sites = set()
        for o, x0, y0, dx, dy in (
                ('V',Y-b+1,y,a,0), ('V',Y+1,y+b-1,a,0),
                ('H',Y-b+1,y+b,0,a), ('H',Y,y,0,a)):
            for j in range(p.d):
                sites.add((o,x0+j*dx,y0+j*dy))
        reflected = {(o,2*Y+1-x-(b if o=='H' else a),t) for o,x,t in sites}
        if not sites<=anchors:
            sites,reflected = reflected,sites
        assert len(sites)==4*p.d and sites<=anchors
        assert not reflected&anchors
        assert all(not (sites&u or reflected&v) for u,v in out)
        out.append((sites,reflected))
    return out


def sweep(p, A):
    """Recover vacancies and check containment and disjointness by tile edges."""
    edges = defaultdict(list)
    for o,x,y in A:
        w,h = (p.b,p.a) if o=='H' else (p.a,p.b)
        assert 0<=x<=p.W-w and 0<=y<=p.H-h
        if o=='H':
            assert x%p.b in (0,1)
        edges[x].append((1,y,y+h))
        edges[x+w].append((-1,y,y+h))
    active = set()
    holes = []
    for x in sorted(edges):
        if x!=0:
            prev=0
            for y,top in sorted(active):
                assert prev<=y
                if y>prev:
                    assert x-last==1
                    holes.append((last,prev,y))
                prev=top
            if prev<p.H:
                assert x-last==1
                holes.append((last,prev,p.H))
        for delta,bottom,top in sorted(edges[x]):
            if delta < 0:
                active.remove((bottom,top))
            else:
                assert (bottom,top) not in active
                active.add((bottom,top))
        last=x
    assert not active and last==p.W
    assert len(holes)==2*p.h-1 and len(A)==p.count
    return holes


def geometry(p,A,tally):
    holes = sweep(p,A)
    d,b,a,h,s = p.d,p.b,p.a,p.h,p.s
    assert all(hi-lo == (a-1 if j%2==0 else 1)
               for j,(_,lo,hi) in enumerate(holes))
    P = [x for x,y,u in holes[::2]]
    K = next(y%a for o,x,y in A if o=='V' and
             x<=P[0]+1<x+a and x%a>s)
    ranks = []
    g=h//8
    for i,(x,y,_) in enumerate(holes[::2],1):
        # Every internal vacancy starts after K+1 vertical tiles.
        if 1<i<h:
            t,r=divmod(y-(K+1)*b,a)
            assert not r and 0<=t<h
            ranks.append(t)
            if g and g+1<=i<=h-g and t<h-g:
                m = x//b
                bits = []
                for k in range(h-g,h):
                    bottom=K*b+k*a
                    row=tuple(sum(('H',j*b+delta,bottom) in A for delta in (0,1))
                              for j in range(m-g,m+g))
                    assert row in ((0,)*g+(1,)*g,(1,)*g+(0,)*g)
                    bits.append(row)
                    tally['horizontal_bits']+=len(row)
                assert len(set(bits))==1
    assert len(set(ranks))==len(ranks)
    tally['internal_advances']+=len(ranks)
    if p.beta<3 or p.q!=threshold(p.beta,s) or s<2:
        return holes
    if K>(p.beta-1)//2:
        A={(o,x,p.H-y-(a if o=='H' else b)) for o,x,y in A}
        returns=[(x,p.H-hi,p.H-lo) for x,lo,hi in holes[1::2]]
        K=p.beta-1-K
    else:
        returns=holes[1::2]
    assert K==(p.beta-1)//2
    assert 2*(p.beta-1)<a
    selected={}
    for o,x,y in A:
        if o!='V' or not P[1]<x<P[-2]:
            continue
        r=y%a
        assert r<p.beta
        k=(y-r*b)//a
        if r<K and k>d:
            w=x%a
            raw,rem=divmod(x-(w-1)*b-1,a)
            n,ell=divmod(raw,b)
            assert not rem and 0<=ell<d and 0<=w<=s
            selected[x,y]=(w,n,ell,r)
    labels=set(selected.values())
    assert len(labels)==len(selected)
    blocks=defaultdict(list)
    totals=Counter()
    for i,(x,y,top) in enumerate(returns,1):
        r=y%a
        t,rem=divmod(y-r*b,a)
        assert not rem and d<t<=p.d+p.h-1 and r!=K
        if r>K:
            continue
        z=sum(map(len,blocks.values()))//K
        n,z0=divmod(x//b,a)
        paid,rem=divmod(P[i-1]//b-(a-1)*i,a)
        assert not rem and n==i+paid and z==z0
        blocks[z].append((n,r))
        if not 2<=i<=h-2:
            continue
        totals[z]+=(K-r)*d
        assert any(all((w,n,ell,j) in labels for j in range(r,K) for ell in range(d))
                   for w in (z,z+1))
    assert len(blocks)==s
    assert all(sorted(j for n,j in block)==list(range(K)) for block in blocks.values())
    narrow=[z for z,v in blocks.items() if v[-1][0]-v[0][0]<=8*K]
    assert sum(totals[z] for z in narrow)*4>=s*K*K*d
    assert len(selected)>=sum(totals.values())
    tally['vertical_targets']+=len(selected)
    if not p.beta%2:
        tally['even_blocks']+=len(blocks)
    # Every real midpoint that is an actual anchor must keep the lifted labels.
    for x,y in selected:
        for dx,dy in ((a,0),(0,b),(a,b),(a,-b),(a*b,a),(a*b,0)):
            if (x+2*dx,y+2*dy) in selected and ('V',x+dx,y+dy) in A:
                assert all(k+n==2*m for k,m,n in zip(selected[x,y],
                    selected[x+dx,y+dy],selected[x+2*dx,y+2*dy]))
                tally['lifted_midpoints']+=1
    return holes


def physical(tally):
    for K,s in ((1,2),(1,3),(2,2),(2,3),(3,2)):
        p=plan(2*K+1,s,2*K*s+1)
        anchors=set(grid_tiles(p))
        wheels=spins(p,anchors)
        masks=range(1<<len(wheels)) if p.count<7500 else (0,1,5,(1<<len(wheels))-1)
        reference=None
        for mask in masks:
            A=anchors.copy()
            for i,(older,newer) in enumerate(wheels):
                if mask>>i&1:
                    A.difference_update(older)
                    A.update(newer)
            holes=geometry(p,A,tally)
            if reference is None:
                reference=holes
            assert holes==reference
            tally['pinwheel_layouts']+=1
        for fx,fy in ((True,False),(False,True),(True,True)):
            B=set()
            for o,x,y in anchors:
                w,h=(p.b,p.a) if o=='H' else (p.a,p.b)
                B.add((o,p.W-w-x if fx else x,p.H-h-y if fy else y))
            geometry(p,B,tally)
            tally['reflections']+=1
    for beta,s,nu in product((2,3,4,5),(3,5),(0,5)):
        h=(beta-1)*s+1
        if h<8:
            continue
        p=plan(beta,s,h+1,nu)
        geometry(p,set(grid_tiles(p)),tally)
        tally['additional_widths']+=1
    for beta,s in ((4,2),(4,3),(4,4),(6,2),(6,3),(8,2),(8,3)):
        p=plan(beta,s,(beta-1)*s+1)
        A=set(grid_tiles(p))
        for fx,fy in product((False,True), repeat=2):
            B=set()
            for o,x,y in A:
                w,h=(p.b,p.a) if o=='H' else (p.a,p.b)
                B.add((o,p.W-w-x if fx else x,p.H-h-y if fy else y))
            geometry(p,B,tally)
            tally['even_sweeps']+=1


def random_access(tally):
    # The final lower visit of the two-band case has z=s-1.
    assert Layout(0,2,3,0,True).anchor(211,5)=='V'
    tally['anchor_queries']+=1
    rng=Random(55)
    for (K,s,nu),even in product(((0,5,0),(1,1,0),(2,3,2),(2**511+1,2**513-1,0),
                   (2**1024+1,2**1024,2**2048+7)),(False,True)):
        if not K and not even:
            continue
        a=Layout(K,s,(2*K+int(even))*s+13,nu,even)
        p=plan(a.beta,s,a.d,nu)
        for idx in [0,1,p.count-2,p.count-1]+[rng.randrange(p.count) for _ in range(8)]:
            g=p.tile_at(idx)
            o = 'H' if g.w==p.b else 'V'
            assert a.anchor(g.x,g.y)==o
            assert a.anchor(g.x+1,g.y+1) is None
            tally['anchor_queries']+=2


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("This audit requires assertions. Remove -O.")
    counts=Counter()
    boxes(counts)
    print('Symbolic boxes checked',dict(counts),flush=True)
    physical(counts)
    print('Physical sweeps checked',dict(counts),flush=True)
    random_access(counts)
    print('All checks passed',dict(counts))
