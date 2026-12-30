"""Cross-check the short reader with enumerated layer states and literal packing."""
from collections import Counter
from dataclasses import replace
from functools import lru_cache
from itertools import product
from random import Random
from profile_tall import Strip, bounds, classify, verify, _floors, _groups, _maxgain

if not __debug__:raise RuntimeError("enable assertions")
stats=Counter()
rng=Random(551230)

def geometry(p,expand=False):
    s=p.strip
    assert p.valid(p.count) and not p.valid(p.count+1)
    if p.count:
        assert verify(s.W,s.H,s.a,s.b,p.count,p)
        assert verify(s.W,s.H,s.b,s.a,1,p)
    assert not verify(s.W,s.H,s.a,s.b,p.count+1,p)
    assert p.first(s.m)==p.count
    assert p.first(0)==s.f*p.pure
    total=0
    cells=set()
    def check(g):
        assert (g.width,g.height) in ((s.a,s.b),(s.b,s.a))
        assert g.columns>0 and g.rows>0
        t=(g.x,g.y,g.x+g.width*g.columns,g.y+g.height*g.rows)
        assert 0<=t[0]<t[2]<=s.W and 0<=t[1]<t[3]<=s.H
        return t
    grids=[p.vertical_grid()] if p.pure else []
    if grids:
        check(grids[0])
        assert grids[0].count==s.f*p.pure
    for i in range(s.m):
        prev=p.first(i)
        for block in p.row(i):
            z=check(block)
            assert z[0]>=p.pure*s.a
            for t in grids:
                y=check(t)
                assert y[0]>=z[2] or y[2]<=z[0] or y[1]>=z[3] or y[3]<=z[1],(p,block,t)
            grids.append(block)
            prev+=block.count
        assert p.first(i+1)==prev
    for g in grids:
        if expand:
            for t in range(g.count):
                point=g.tile(t)
                assert point==p.tile(total+t)
                x,y,w,h=point
                for pos in product(range(x,x+w),range(y,y+h)):
                    assert pos not in cells
                    cells.add(pos)
                stats["expanded_tiles"]+=1
        total+=g.count
    assert total==p.count
    if expand:
        assert len(cells)==p.count*s.a*s.b
    stats["layouts"]+=1
    stats["grids"]+=len(grids)
    stats["pure_layouts"]+=int(p.pure>0)
    stats["layers_and_columns"]+=int(p.pure>0 and p.active>0)


def layers(a,u,w,m,B):
    # Dynamic programming over ordered gains and whether the preceding
    # layer was active. No adjacency formula or hull is used here.
    choices=[(0,0)]+[(x,(x*u+w)//a) for x in range(B+1)]
    old={(0,False):0}
    for _ in range(m):
        new={}
        for (use,active),score in old.items():
            for cost,gain in choices:
                total=use+cost+int(active and gain>0)
                if total>B:break
                key=(total,gain>0)
                new[key]=max(new.get(key,0),score+gain)
        old=new
    return max(old.values())


def base(a,u,w,m,B):
    old=[0]*(B+1)
    for _ in range(m):
        old=[max(old[c-x]+(x*u+w)//a for x in range(c+1)) for c in range(B+1)]
    return old[B]


def hulls():
    for _ in range(900):
        a,u,t,q=(rng.randrange(-100,101),rng.randrange(1,80),rng.randrange(-120,150),rng.randrange(1,90))
        want=[]
        for x in range(q+1):
            y=(a*x+t)//u
            while len(want)>1:
                i,j=want[-2]
                l,r=want[-1]
                if (r-j)*(x-i)>(y-j)*(l-i): break
                want.pop()
            want.append((x,y))
        assert _floors(q,a,u,t)==want
        stats["hulls"]+=1


def trials():
    memo={}
    for a in range(2,9):
      for u in range(1,a):
       for f in range(2,(a-1)//u+2):
        b=a+u
        m=f+1
        for W in range(1,17*b):
            s=Strip(a,u,f,W)
            p=s.optimum()
            assert 0<=s.upper()-p.count<=1
            jlist=[]
            for j in range(W//a+1):
                B,z=divmod(W-j*a,b)
                key=(a,u,z,m,B)
                if key not in memo:
                    best=layers(*key)
                    assert _groups(*key,best) is not None
                    assert _groups(*key,best+1) is None
                    assert _maxgain(*key)==base(*key)
                    memo[key]=m*B+best
                    stats["layer_dps"]+=1
                jlist.append(memo[key]+f*j)
            assert p.count==max(jlist),(s,p,max(jlist),jlist)
            M=s.M
            assert p.count<=s.W*s.H//(s.a*s.b)
            q=W//a-M
            stats["widths"]+=1
            stats["high_remainder"]+=int(s.w>=a)
            stats["beyond_first"]+=int(q>=2)
            stats["narrow"]+=int(a<f*u)
            stats["one_short"]+=int(p.count<s.upper())
            stats["strict_improvement"]+=int(p.count>jlist[0])
            stats["several_changes_improvement"]+=int(p.count>jlist[0] and q>=2)
            possible=[j for j in s.trials(p.count) if jlist[j]==p.count]
            assert len(s.trials(p.count))<=4 and possible
            special=(0,s.d,s.d+1,s.f-(p.count-s.m*s.M)+1)
            if len(possible)==1 and special.count(possible[0])==1:
                keyname="only_trial_%d"%special.index(possible[0])
                if not stats[keyname]:
                    print("sole retained trial",s,"N",p.count,"choices",special,"success",possible,flush=True)
                stats[keyname]+=1
            if p.pure or (W*17+a*u)%41==0:
                geometry(p,expand=W<=40)
            if p.count and (W+u)%43==0:
                assert classify(W,s.H,s.b,s.a,p.count).valid(p.count)
                assert classify(W,s.H,s.a,s.b,p.count+1) is None
    print("all-column and layer checks",dict(stats),flush=True)


def counterfamilies():
    for r in range(2,9):
        m=r**4;f=m-1;d=r*r;j=d+1-r;M=m*r+j-1
        for u in (1,7,10**111+7):
            a=(m-1)*r*u+1
            s=Strip(a,u,f,M*(a+u)+a-d*u)
            p=s.optimum()
            assert p.count==m*(M+1)-j
            assert s.try_columns(m*M+r**3+1,0) is None
            assert s.try_columns(m*M+r**3,0)
            assert p.valid(p.count)
            stats["first_change"]+=1
    for f in range(5,31):
        for u in (f+3,2**300+19):
            a=(f-1)*u+1;s=Strip(a,u,f,(f+2)*a)
            p=s.optimum()
            assert s.W//s.a-s.M==2
            assert p.count==f*(f+2)
            target=s.m*s.M+(2*f+2)//3
            assert s.try_columns(target,0) and not s.try_columns(target+1,0)
            geometry(p)
            stats["second_change"]+=1
    print("counterfamilies",stats["first_change"],stats["second_change"],flush=True)


def literal(s,n,budget=100000):
    """Cell oracle with area and residue cutoffs. An orientation or an
    untreated unit cell can occupy the earliest still-free cell.
    Budget overruns return None rather than reporting exclusion.
    """
    W,H=sorted((s.H,s.W))
    if not n:
        return True
    p=s.a*s.b
    if W*H<n*p:
        return False
    patterns=[]
    for w,h in ((s.a,s.b),(s.b,s.a)):
        if w>W or h>H:
            continue
        stencil=sum(((1<<w)-1)<<(i*W) for i in range(h))
        patterns.append((w,h,stencil))
    # Every remaining tile must meet each product residue modulo a.
    parts=[sum(1<<(j*W+i) for i in range(x,W,s.a) for j in range(y,H,s.a))
           for x,y in product(range(s.a),repeat=2)]
    seen=0
    @lru_cache(maxsize=None)
    def visit(free,k):
        nonlocal seen
        seen+=1
        if seen>budget:
            raise OverflowError
        if k==0:return True
        if free.bit_count()<k*p:return False
        if any((free&piece).bit_count()<k for piece in parts):return False
        atom=free&-free
        i=atom.bit_length()-1
        y,x=divmod(i,W)
        for w,h,z in patterns:
            if x+w<=W and y+h<=H and (z<<i)&free==z<<i and visit(free^(z<<i),k-1):
                return True
        return visit(free^atom,k)
    try:
        return visit((1<<(W*H))-1,n)
    except OverflowError:
        return None
    finally:
        visit.cache_clear()
        stats["oracle_states"]+=seen


def records():
    probes=[Strip(3,1,3,W) for W in (25,37,49)]
    for a in (2,3,4):
      for u in range(1,a):
       for f in range(2,(a-1)//u+2):
        for W in range(1,25):
            probes.append(Strip(a,u,f,W))
    for s in probes:
        p=s.optimum()
        geometry(p,True)
        no=literal(s,p.count+1,150000)
        if no is None:
            print('search budget reached',s,flush=True)
            stats["bounded_out"]+=1
            continue
        assert not no,(s,p)
        stats["oracle_optima"]+=1
        stats["oracle_nonarea"]+=int((p.count+1)*s.a*s.b<=s.H*s.W)
        stats["oracle_beyond_first"]+=int(s.W//s.a-s.M>=2)
        stats["oracle_one_short"]+=int(s.upper()>p.count)
        if p.count and rng.randrange(3)==1:
            ans=literal(s,p.count,30000)
            if ans is not None:
                assert ans
                stats["oracle_yes"]+=1
    print("cell checks",{k:t for k,t in stats.items() if k.startswith("oracle") or k=="bounded_out"},flush=True)


def malformed():
    for args in ((1,1,2,1),(2,2,1,4),(3,1,5,5),(3,1,3,0),(2,True,2,6),
                 (3,0,3,10),(3,2,3,3),(5,4,3,5)):
        try:
            Strip(*args)
        except ValueError:pass
        else:raise AssertionError(args)
    p=Strip(3,1,3,25).optimum()
    for obj in (((1,0),),((0,1),),((-1,2),),((2,1),(2,1)),((1,False),),((1,1),)*4,
                ([1,2],),(2,),((2,100),),((100,1),),[()],False):
        assert not replace(p,groups=obj).valid(0)
    for j in (-1,True,p.strip.W//p.strip.a+1):
        assert not replace(p,pure=j).valid(0)
    for k in (-1,p.count,False):
        try:
            p.tile(k)
        except IndexError:pass
        else:raise AssertionError(k)
    for a in range(2,16):
        for u in range(1,a):
            for f in range(1,a+4):
                H=max(f*(a+u),(f+1)*a+u)
                allowed=H//a==f+1 and H//(a+u)==f and H-(f+1)*a<2*u
                try:
                    s=Strip(a,u,f,5*a)
                except ValueError:
                    assert not allowed
                else:
                    assert allowed and s.H==H and s.f==f

    dims=(88,22,5,7)
    opt,p=bounds(*dims)
    assert opt==55 and verify(*dims,55,p) and verify(88,22,7,5,54,p)
    assert not verify(*dims,56,p) and not verify(87,22,5,7,1,p)
    assert not verify(88,24,5,7,1,p)
    assert verify(88,23,5,7,1,p) and not verify(88,22,4,7,1,p)
    assert not verify(*dims,0,p) and not verify(*dims,True,p)
    assert not verify(*dims,1,None) and not verify(*dims,1,replace(p,pure=True))
    for i in range(4):
        for value in (0,True,2.0,None):
            bad=dims[:i]+(value,)+dims[i+1:]
            assert not verify(*bad,1,p)
            try:
                bounds(*bad)
            except ValueError:pass
            else:raise AssertionError(bad)
    damaged=replace(p)
    object.__setattr__(damaged,"extra",0)
    assert not verify(*dims,1,damaged)
    damaged=replace(p,strip=replace(p.strip))
    object.__setattr__(damaged.strip,"u",2.0)
    assert not verify(*dims,1,damaged)
    assert not verify(*dims,1,replace(p,groups=((True,1),)))
    assert bounds(3,15,3,5)==(None,None)
    assert bounds(10,10,3,3)==(None,None)
    print("malformed inputs and plans rejected",flush=True)


def random_access():
    cases=[]
    for h in (40,120,300):
        f=2**h+5
        u=2**(h+4)+7
        for a in ((f-1)*u+1,f*u-1,f*u+1,f**2*u+1):
            for M in (f,3*f-1,f*f+f+2):
                for z in (0,1,a//2,a-1,a,a+u-1):
                    cases.append(Strip(a,u,f,M*(a+u)+z))
    i,j=1,1
    for _ in range(1100):
        i,j=j,i+j
    cases.append(Strip(5*i+j,i,6,(1<<1100)*(6*i+j)+2))
    for s in cases:
        p=s.optimum()
        assert p.valid(p.count) and not p.valid(p.count+1)
        assert verify(s.W,s.H,s.a,s.b,p.count,p)
        assert len(s.trials(p.count))<=4
        assert p.count<=s.W*s.H//(s.a*s.b)
        for k in (0,p.count-1,p.count//2,rng.randrange(p.count)):
            x,y,w,h=p.tile(k)
            assert (w,h) in ((s.a,s.b),(s.b,s.a))
            assert 0<=x<=s.W-w and 0<=y<=s.H-h
        for i in (0,1,s.m//2,s.m-1):
            assert p.first(i+1)-p.first(i)==sum(g.count for g in p.row(i))
            if i:
                for X in p.row(i-1):
                    for Y in p.row(i):
                        assert X.x+X.width*X.columns<=Y.x or Y.x+Y.width*Y.columns<=X.x or X.y+X.height<=Y.y
        stats["large"]+=1
        stats["max_f_bits"]=max(stats["max_f_bits"],s.f.bit_length())
        stats["max_tile_bits"]=max(stats["max_tile_bits"],s.a.bit_length())
        stats["max_width_bits"]=max(stats["max_width_bits"],s.W.bit_length())
    print("large instances", {k:v for k,v in stats.items() if k=="large" or k.startswith("max_")},flush=True)




def extra_profiles():
    """Check raw admissibility and the two elementary height regimes."""
    for a in range(2,10):
        for u in range(1,a):
            b=a+u
            for H in range(b,(a+3)*b+u):
                f=H//b
                valid=H//a==f+1 and u<=H-(f+1)*a<2*u
                if not valid:
                    try:
                        classify(2*a,H,a,b,1)
                    except ValueError:
                        stats["outside"]+=1
                    else:raise AssertionError((a,b,H))
                    assert bounds(2*a,H,a,b)==(None,None)
                    continue
                for W in (a-1,a,2*b,3*a+u,7*b+a-1):
                    s=Strip(a,u,f,W)
                    assert s.H<=H
                    plan=s.optimum()
                    assert bounds(W,H,b,a)==(plan.count,plan)
                    assert plan.count==s.upper() or (a>(f-1)*u and f>1)
                    if a<=(f-1)*u or f==1:
                        geometry(plan)
                        stats["two_grid" if f>=2 else "one_tall"]+=1
                    if s.H<H:stats["extra_height"]+=1
                    assert classify(W,H,b,a,plan.count+1) is None
                    if plan.count:assert verify(W,H,a,b,plan.count,classify(W,H,a,b,plan.count))
                    if a<=4 and W<=3*a and (a<=(f-1)*u or f==1):
                        assert literal(s,plan.count+1,40000) is False
                        stats["extra_oracle"]+=1
    print("raw profile checks",{k:stats[k] for k in ("outside","one_tall","two_grid","extra_height","extra_oracle")},flush=True)

if __name__=="__main__":
    malformed()
    extra_profiles()
    hulls()
    counterfamilies()
    trials()
    records()
    assert not stats['bounded_out']
    random_access()
    print("final totals",dict(stats))
