"""Check small staircases, source labels, expanded boxes and large tile queries."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd

import layer_extension as ly
import lifted_schedule as ls
from crossing_times import _plans, max_cut_cost


def board(R,z,d,q,M,rho=1,den=3,g=1,mu=1,nu=1):
    """Make an instance with floor(Z/Delta)=M and fraction slightly below rho/den."""
    T=q*R-z
    assert gcd(R,z)==gcd(rho,den)==gcd(mu,nu)==gcd(mu,den)==1
    assert 0<rho<=den
    r=R*d
    E=r*(den*M+rho)+den
    e=E*g
    K=d*e*R*T
    t0=mu*pow(rho,-1,den)%den
    t1=(-den*pow(nu,-1,mu))%mu
    base=K+E+mu*nu*den
    t=base+(t0-base)%den
    t+=den*((t1-t)*pow(den,-1,mu)%mu)
    s=(rho*t-mu)//den
    J=M*t+s
    b=r*J+t
    a=(nu*b+E)//mu
    Z=J*a
    p=a*b
    assert E==mu*a-nu*b and 0<s<t and (Z+1)%b==0
    W=(q+1)*p-d*(R+T)*Z-r
    H=g*(R*mu*a+T*nu*b)
    n,rem=divmod(W*H-K,p)
    rec=W,H,a,b,n
    assert rem==0 and min(a,b)>K
    plan=next(P for P,strict in _plans(*rec) if P.a==a and P.R==R and strict)
    assert (plan.m0,plan.n0)==(g*mu,g*nu) and Z//(p-r*Z)==M
    return rec


def donor(z,h,M,s):
    """Translate a small integral lifted table into runs on the source bands."""
    d=1
    t=ls.Table(z,h,d,M)
    R,T,q=t.R,t.T,t.q
    runs=[]
    prev=[(0,0,0)]*R
    V=(q+1,z,R)
    for j in range(1,T+1):
        down=(0,0,0)
        for i in range(1,R+1):
            raw=t.cell(i,j)
            assert all(v.denominator==1 for v in raw)
            x,_,Q,e,f=map(int,raw)
            a,b=(e,f,Q+x),(e,f,Q)
            if prev[i-1]!=a:
                runs.append(ly.Run(R-i+j-1,R-i,True,prev[i-1],a))
            if down!=b:
                runs.append(ly.Run(R-i+j,R-i+1,False,down,b))
            prev[i-1]=b
            down=a
        if down!=V:
            runs.append(ly.Run(j-1,0,False,down,V))
    for i,p in enumerate(prev,1):
        if p!=V:
            runs.append(ly.Run(R-i+T,R-i,True,p,V))
    return ly.Script(1,M,s,tuple(runs))


def tiny(stats):
    """Check every square independently, including Figure 1."""
    for k in range(1,10):
        for a,b,mu,nu,S,r in ((7,3,1,2,7,1),(5,3,1,1,10,4),(3,5,2,1,6,1)):
            A,N=a*mu,b*nu
            E=A-N
            box=ly.Stair(0,0,a,b,mu,nu,S,r,k)
            W,H,n=box.size()
            assert (W,H)==(k*S-r,k*N+E) and W*H-n*a*b==(k-1)*r*E
            if a==7:assert n==2*k*k
            occupied=set()
            for i in range(1,n+1):
                x,y,w,h=box.tile(i)
                assert (w,h) in ((a,b),(b,a))
                for pt in product(range(x,x+w),range(y,y+h)):
                    assert pt not in occupied
                    occupied.add(pt)
            expected=set(product(range(W),range(H)))
            for j in range(1,k):
                for pt in product(range(j*S-r,j*S),range(j*N,j*N+E)):
                    expected.remove(pt)
            assert occupied==expected
            stats['unit cells']+=len(occupied)
            stats['individual tiles']+=n
            stats['small stairs']+=1


def panel_check(script,args,stats):
    """Check every band, every tall rank and the full cut order of one source."""
    h,M,s,runs=script
    p=next(_plans(*args))[0]
    R,T,d=p.R,p.T,p.d
    q=-(-T//R)
    z=q*R-T
    r,C,u=d*R,d*z,d*T
    S=p.a*p.b-r*p.Z
    rho=Fraction(p.Z,S)-M
    assert 0<rho<1 and (R,z)==(11,6) and q==(r-C)*M+3
    U,V=(0,0,0),(q+1,C,r)
    labels={U,V}
    for ell,f,j in product(range(1,q+1),range(C+1),range(r+1)):
        if 0<=ell*r-f-j<=u:
            labels.add((ell,f,j))
    def key(t):
        ell,f,j=t
        y=f*rho
        return ell+f*M+y//1,y%1,f,-j
    def coord(t):
        ell,f,j=t
        return ell*S+f*p.Z-j
    def phase(t):
        ell,f,j=t
        return ell*r-f-j
    def seam(t):
        ell,f,j=t
        return (ell+int(f*rho)-s+M-1)//M
    assert sorted(labels,key=key)==sorted(labels,key=coord)
    assert coord(U)==0 and coord(V)==p.W and len(set(map(coord,labels)))==len(labels)
    stats['cuts ordered']+=len(labels)
    by_band=defaultdict(list)
    by_rank=defaultdict(list)
    chosen=set()
    for run in runs:
        k,t,w,l,v=run
        assert l in labels and v in labels and coord(l)<coord(v)
        assert 0<=k<h*(R+T) and 0<=t<=h*R-w
        by_band[k].append(run)
        if w:
            assert phase(l)==phase(v)
            by_rank[t].append(run)
            if seam(l)!=seam(v):
                assert seam(v)-seam(l)==1 and k not in chosen
                assert l[2]==0 and v==(l[0]+1,l[1],r)
                chosen.add(k)
        else:
            assert l[2]==v[2]
    assert len(chosen)==55
    for k in range(h*(R+T)):
        line=sorted(by_band[k],key=lambda x:coord(x.left))
        if k in chosen:assert sum(x.tall for x in line)==1
        last=U
        for run in line:
            assert run.left==last
            last=run.right
            for above in by_band.get(k+1,[]):
                if coord(above.left)<coord(run.right) and coord(run.left)<coord(above.right):
                    assert run.rank+run.tall<=above.rank
                    stats['rank comparisons']+=1
        assert last==V
    for t in range(h*R):
        last=U
        for run in sorted(by_rank[t],key=lambda x:coord(x.left)):
            assert coord(last)<=coord(run.left) and last[:2]==run.left[:2]
            last=run.right
        assert last==V



def inspect(args,cert,stats):
    """Sweep physical rectangles and check staircase count boundaries."""
    assert cert is not None
    W,H,a,b,n=args
    if cert.transpose:W,H=H,W
    used=offset=0
    for height,reps,boxes in cert.panels:
        events=[]
        start=0
        for idx,box in enumerate(boxes):
            x,y=box.x,box.y
            w,v,total=box.size()
            assert 0<=x<x+w<=W and 0<=y<y+v<=height
            events.extend(((x,1,idx,y,y+v),(x+w,0,idx,y,y+v)))
            if isinstance(box,ly.Stair):
                _,_,aa,bb,mu,nu,S,r,k=box
                A,N=aa*mu,bb*nu
                assert (aa,bb) in ((a,b),(b,a))
                assert (S-r)%bb==S%aa==0 and A>N>0
                assert total*aa*bb==w*v-(k-1)*r*(A-N)
                for j in sorted({0,k//2,k-1}):
                    count=j*(total//k)
                    for X,Y,width,dx,dy,rows in (
                        (x,y+j*N+(A-N),j*S,aa,bb,nu),
                        (x+j*S,y+j*N,S-r,bb,aa,mu),
                        (x+(j+1)*S-r,y+j*N,(k-1-j)*S,aa,bb,nu)):
                        if width==0:continue
                        assert width%dx==0
                        cols=width//dx
                        for pos in (0,cols*rows-1):
                            expected=X+pos%cols*dx,Y+pos//cols*dy,dx,dy
                            assert box.tile(count+pos+1)==expected
                            stats['stair tile comparisons']+=1
                        count+=cols*rows
                    assert count==(j+1)*(total//k)
                stats['extended stairs']+=1
            else:
                assert box.dx*box.dy*total==w*v
                stats['ordinary grids']+=1
            start+=total
        active={}
        for _,flag,idx,y,Y in sorted(events):
            if not flag:
                assert active.pop(idx)==(y,Y)
            else:
                active[idx]=(y,Y)
                last=0
                for l,r in sorted(active.values()):
                    assert last<=l
                    last=r
        assert not active
        for j in {0,reps-1}:
            for pos,box,k in ((1,boxes[0],1),(start,boxes[-1],boxes[-1].size()[2])):
                x,y,dx,dy=box.tile(k)
                y+=offset+j*height
                expected=(y,x,dy,dx) if cert.transpose else (x,y,dx,dy)
                assert cert.tile(used+j*start+pos)==expected
        used+=start*reps
        offset+=height*reps
    assert offset<=H and used==n
    stats['layouts']+=1
    stats['largest count bits']=max(stats['largest count bits'],n.bit_length())


def negative(args,c):
    panel,=c.panels
    first=panel.boxes[0]
    stair=next(b for b in panel.boxes if isinstance(b,ly.Stair))
    for bad in (None,True,tuple.__new__(ly.Certificate,(False,)),c._replace(transpose=0),
                c._replace(panels=(panel._replace(height=True),)),
                c._replace(panels=(panel._replace(copies=2),))):
        assert not ly.verify(*args,bad)
    for bad in (first._replace(x=-1),first._replace(x=True),
                stair._replace(step=0),stair._replace(gap=stair.step),
                stair._replace(copies=0),stair._replace(nu=True),
                tuple.__new__(ly.Stair,(0,)),None,first):
        changed=panel._replace(boxes=panel.boxes+(bad,))
        assert not ly.verify(*args,c._replace(panels=(changed,)))
    for bad in (True,0,-1,args[-1]+1,1.0):
        try:c.tile(bad)
        except IndexError:continue
        raise AssertionError(bad)


def main():
    stats=Counter()
    tiny(stats)
    print('Local staircases',dict(stats))
    seed=ly.translated_seed(3,1,5,1,2)
    args=board(3,1,1,17,7)
    assert args==(63318158050,12705791,239797,239728,13994825)
    W,H,a,b,n=args
    for scale,flip,swap in product((1,7),(False,True),(False,True)):
        walls=(scale*W+scale-1,scale*H+scale//2)
        sides=(scale*a,scale*b)
        inp=(walls[::-1] if flip else walls)+(sides[::-1] if swap else sides)+(n,)
        cert=ly.stretch(*inp,[(seed,1)],regular=True)
        assert ly.verify(*inp,cert)
        panel,=cert.panels
        assert len(panel.boxes)==115
        steps=[b.copies for b in panel.boxes if type(b) is ly.Stair]
        assert steps==[4]*6
        inspect(inp,cert,stats)
    cert=ly.stretch(*args,[(seed,1)],regular=True)
    negative(args,cert)
    assert ly.stretch(*args,[(seed._replace(runs=seed.runs[:-1]),1)],regular=True) is None
    print('Translated example',dict(stats))
    for R,z,d in ((2,1,1),(3,1,2),(3,2,1),(5,3,2)):
        D=R-z
        period=2**80
        inp=board(R,z,d,period*D+1,(period-1)//d)
        seed=ly.translated_seed(R,z,10,1,4)
        cert=ly.stretch(*inp,[(seed,1)],regular=True)
        inspect(inp,cert,stats)
    src=donor(6,1,13,11)
    panel_check(src,board(11,6,1,68,13),stats)
    print('Panel and large translated layouts',dict(stats))
    for M in (14,32,2**90):
        for g,mu,nu in ((1,1,1),(2,2,3)):
            inp=board(11,6,1,5*M+3,M,1,3,g,mu,nu)
            p=next(_plans(*inp))[0]
            assert p.e*(11*p.m0)<g*p.b
            assert max_cut_cost(11,6,p.a*p.b-11*p.Z,p.Z)==5*M+3
            assert ls.decide(*inp)
            cert=ly.stretch(*inp,[(src,g)])
            inspect(inp,cert,stats)
            panel,=cert.panels
            assert panel.copies==g and len(panel.boxes)==2697
            assert sum(type(v) is ly.Stair for v in panel.boxes)==55
            assert all(v.copies==M-12 for v in panel.boxes if type(v) is ly.Stair)
    print('Total',dict(stats))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
