"""Independent coefficient, geometry and five-input replays. Assertions required."""

from collections import Counter
from fractions import Fraction

import crossing_times as old
import flexible_layers as app
from layer_extension import Stair

OPENING = (133268927,1752520,11234,11155,1863751)
SMALL_WASTE = (30127064720,26422087,168365,168286,28094683)
BASE = (141275217,549665,10584,10565,694456)


def symbolic():
    """Use all eighteen columns of the state diagram, independently of the reader."""
    events,marks = app._EVENTS,app._SWITCHES
    word = app._WORD
    assert len(word) == len(app._DIGITS) == 52 and len(set(events)) == 17
    assert all(list(sw) == [h for h in events if h in sw] for _,*sw in marks.values())
    matrix = [[marks[a][0] for a in word]]
    for h in events:
        matrix.append([t^(h in marks[a][1:]) for a,t in zip(word,matrix[-1])])
    assert all(sum(states)==15 for states in matrix)
    runs = []
    for k,digits in enumerate(app._DIGITS):
        current = 0
        line = []
        start = (0,0,0,0)
        for t,states in enumerate(matrix):
            p,w = sum(states[:k]),states[k]
            if t < 17:
                next_line = matrix[t+1]
                if p==sum(next_line[:k]) and w==next_line[k]:
                    continue
                h = events[t]
                i,j = (current,h-current) if w else (h-current,current)
                assert 0<=i<=37 and 0<=j<=15
                current = i if next_line[k] else j
                ell = -(-h//15)
                end = (ell,ell*15-h,j,int(digits[len(line)]))
            else:
                assert current==(37 if w else 15)
                assert len(digits)==len(line)
                end=(4,8,15,7)
            line.append((p,w,start,end))
            start=end
        runs.append(line)
    assert list(app._bands()) == runs
    delayed = Counter()
    cells = [[],[]]
    taller = [0]*5
    def comparison(a,b):
        l,f,j,c = a
        m,g,k,d = b
        u,v,t = m-l,g-f,j-k
        assert u>=0
        if d<c:
            assert (c,d)==(4,3) and v>=1 and t>=0
            return 1
        if v<0:
            assert u>=1 and (t>=0 or u>=2)
            if v==-4:
                assert (c,d) in ((0,4),(3,7),(0,7))
                return 3
            assert -3<=v<=-1 and d-c>=3
            return 2
        assert u>0 or v>0 or t>=0
        return 0

    vertical=0
    for k,line in enumerate(runs):
        for p,w,a,b in line:
            assert p+w<=15
            cells[0].append(comparison(a,b))
            l,f,j,c=a
            h,g,i,d=b
            assert (c,d) in ((0,0),(0,3),(0,4),(0,7),(3,3),(3,7),(4,3),(4,4),(4,7),(7,7))
            if w:
                assert 15*(h-l)+f-g+j-i==0
                if c!=d:
                    assert sum(run[1] for run in line)==1
                    assert (h,g,j,i)==(l+1,f,0,15)
                    delayed[c,d]+=1
                dm = {0:0,3:3,4:3,7:7}
                for index,value in enumerate((h-l,g-f,j-i,dm[d]-dm[c],int(d==4)-int(c==4))):
                    taller[index]+=value
            else:
                assert i==j
            if k==51:
                continue
            for q,v,u,z in runs[k+1]:
                if p+w<=q:
                    vertical+=1
                else:
                    cells[1].append(comparison(z,a))
    assert [[s.count(i) for i in range(4)] for s in cells]==[[208,6,26,10],[419,8,32,0]]
    assert vertical==782
    assert taller==[60,120,-780,105,0]
    assert delayed=={(0,3):6,(0,4):7,(3,7):6,(4,7):7,(0,7):2}
    print("Widths",len(cells[0]),"adjacent pairs",vertical+len(cells[1]),"staircases",sum(delayed.values()))


def instance(w,d,reciprocal,mu=1,nu=1):
    """Realize spacing just above 1/reciprocal, with small positive waste."""
    gamma,eta = (reciprocal/d).as_integer_ratio()
    r,T = 15*d,15*w+7
    e = r*gamma + eta
    K = r*e*T
    if mu == 1:
        period = eta
        rem = pow(gamma,-1,period)
    else:
        assert mu==2 and nu%2 and gamma%2
        period=2*eta
        rem=(eta+2)*pow(gamma,-1,period)
    t = 2*K+1
    t += (rem-t)%period
    j,rest=divmod(gamma*t-mu,eta)
    assert not rest
    b=r*j+t
    a,rest=divmod(nu*b+e,mu)
    assert not rest and (a*j+1)%b==0 and K<min(a,b)
    Z=a*j
    W=(w+2)*a*b-d*(15+T)*Z-r
    H=15*mu*a+T*nu*b
    n,rest=divmod(W*H-K,a*b)
    assert not rest and W>=max(a,b)
    return W,H,a,b,n


def threshold(w):
    m,r=divmod(w,7)
    return m+(Fraction(r*r-1,8*r) if r%2 else Fraction(r,8))


def rectangle(events,x,y,w,h,sign):
    assert min(w,h)>0
    events[x,y]+=sign
    events[x+w,y+h]+=sign
    events[x+w,y]-=sign
    events[x,y+h]-=sign


def geometry(args,stats):
    """Compare the exact union of grids and gaps with each staircase box."""
    A,B,a,b,n=args
    c=app.decide(*args)
    assert app.verify(*args,c) and not c.transpose
    boxes=c.panels[0].boxes
    assert len(boxes)<=250
    prior=[]
    start=0
    area=0
    for box in boxes:
        X,Y=box.x,box.y
        w,h,count=box.size()
        assert 0<=X<X+w<=A and 0<=Y<Y+h<=B
        for x,y,W,H in prior:
            assert x+W<=X or X+w<=x or y+H<=Y or Y+h<=y
            stats["physical pairs"]+=1
        prior.append((X,Y,w,h))
        area+=count*a*b
        if type(box) is Stair:
            stats["staircases"]+=1
            _,_,u,v,m,p,S,r,k=box
            M,N=u*m,v*p
            assert M>N and 0<r<S
            events=Counter()
            rectangle(events,X,Y,w,h,-1)
            done=0
            for j in range(k):
                y=Y+j*N
                for x,l,left,H,dx,dy in (
                        (X,y+M-N,j*S,N,u,v),
                        (X+j*S,y,S-r,M,v,u),
                        (X+(j+1)*S-r,y,(k-1-j)*S,N,u,v)):
                    if not left:
                        continue
                    rectangle(events,x,l,left,H,1)
                    assert left%dx==H%dy==0
                    cols,rows=left//dx,H//dy
                    for off in (0,cols*rows-1):
                        want=x+dx*(off%cols),l+dy*(off//cols),dx,dy
                        assert box.tile(done+off+1)==want
                        stats["wing and middle reads"]+=1
                    done+=cols*rows
                if j+1<k:
                    rectangle(events,X+(j+1)*S-r,y+N,r,M-N,1)
            assert done==count and not any(events.values())
        for t in (1,count):
            assert c.tile(start+t)==box.tile(t)
            stats["box boundary reads"]+=1
        start+=count
    assert start==n and area==n*a*b


def original(stats):
    for args in (OPENING,SMALL_WASTE,BASE):
        assert old.decide(*args) is None
        geometry(args,stats)
    assert app.decide(*OPENING).tile(1)==(0,0,11234,11155)
    assert app.decide(*OPENING).tile(OPENING[-1])==(133257693,1741365,11234,11155)
    for w in range(1,31):
        for d in ((1,) if (w%7)%2 else (1,2,3)):
            cap=threshold(w)
            for t in (cap,cap+Fraction(1,32)):
                if not t:
                    continue
                args=instance(w,d,t)
                positive=t==cap
                for fractional in (False,True):
                    plan=app.decide(*args,fractional=fractional)
                    if positive:
                        assert app.verify(*args,plan)
                    else:
                        assert plan is False, (w,d,t,args,plan,list(old._plans(*args)))
                    stats["ratio YES" if positive else "ratio NO"]+=1
    for m in (0,1,2,3,7,25):
        for J in sorted({0,m//2,m}):
            t=Fraction(4*J+1,4)
            geometry(instance(7*m+2,1,t,2,3),stats)
    for m,d in ((1,1),(2,2),(32,2**17),(2**127,2**129),(2**1024,1)):
        W,H,a,b,n=instance(7*m+2,d,Fraction(4*m+1,4),2,5)
        for g in (1,9):
            for flip in (False,True):
                for swap in (False,True):
                    X,Y=W*g+g-1,H*g+g//2
                    args=(*( (Y,X) if flip else (X,Y)),*((b*g,a*g) if swap else (a*g,b*g)),n)
                    certificate=app.decide(*args)
                    assert app.verify(*args,certificate)
                    assert len(certificate.panels[0].boxes)<=250
                    for j in (1,n//2,n-1,n):
                        x,y,u,v=certificate.tile(j)
                        assert (u,v) in (args[2:4],args[3:1:-1])
                        assert 0<=x<x+u<=args[0] and 0<=y<y+v<=args[1]
                        stats["scaled or transposed reads"]+=1
                    stats["largest bit length of tile count"]=max(stats["largest bit length of tile count"],n.bit_length())
    assert app.decide(20,20,2,4,1) is None
    good=app.decide(*OPENING)
    assert not app.verify(*BASE,good)
    for panel in good.panels:
        for bad in (panel._replace(height=True),panel._replace(copies=2),panel._replace(boxes=panel.boxes[1:])):
            assert not app.verify(*OPENING,good._replace(panels=(bad,)))


def odd_scales(stats):
    """Sharp overlap of the two old tests, including v=0, and actual boards."""
    from math import gcd,ceil
    for m in range(13):
        for s in (1,3,5):
            L=8*m+s
            C=(s*L-1)//8
            w=7*m+s
            assert s*L-8*C==1
            for d in range(1,20):
                common=gcd(d,C)
                D=d//common
                # Independent scan of the short denominator condition.
                best=max((Fraction(h*d,ceil(Fraction(8*h*d,L)))
                          for h in range(1,w)),default=Fraction())
                assert (best<=Fraction(C,s))==(D==1)
                if D==1:
                    stats['odd sharp parameter pairs']+=1
                    for offset in (Fraction(0),Fraction(1,32)):
                        target=Fraction(C,s)+offset
                        if not target:
                            continue
                        args=instance(w,d,target)
                        ans=app.decide(*args,fractional=True)
                        if offset:
                            assert ans is False
                            stats['odd NO']+=1
                        else:
                            assert app.verify(*args,ans)
                            stats['odd YES']+=1
                    continue
                v=(-L*pow(C//common,-1,D))%D
                h,r=divmod(L+(C//common)*v,D)
                j=8*common+s*v
                assert not r and 1<=h<w
                assert s*h*d-C*j==common and L*j-8*h*d==v
                target=Fraction(h*d,j)
                assert Fraction(C,s)<target<=min(best,Fraction(L,8))
                args=instance(w,d,target)
                p,strict=next(old._plans(*args))
                x=Fraction(d*p.Z,p.a*p.b-15*d*p.Z)
                assert strict and Fraction(C,s)<x<target
                assert ceil(Fraction(8*d*h,L))<=d*h/x and 7*x<=w and 7*ceil(8*x)<=8*w
                assert max(ceil(i*x)+ceil((7-i)*x) for i in range(8))>w
                assert app.decide(*args) is None and app.decide(*args,fractional=True) is None
                stats['odd open cases']+=1
                if not v:
                    stats['zero residue cases']+=1
    args=(2340177221170016,6627527372,46673041,46672691,7119858092)
    assert app.decide(*args) is None
    p,strict=next(old._plans(*args))
    x=Fraction(p.d*p.Z,p.a*p.b-15*p.d*p.Z)
    assert strict and (p.R,p.T,p.d,p.e,p.m0,p.n0)==(15,127,2,350,1,1)
    assert p.Z==1466856*p.a and 1<x<Fraction(9,8) and 9<=10/x
    for k in (0,1,10,100,1024):
        m=1<<k
        args=instance(7*m+2,1,Fraction(4*m+1,4))
        c=app.decide(*args)
        assert app.verify(*args,c)
        assert c.panels[0].boxes[1].copies==1+3*m


def manuscript():
    """Recover the two printed tables and check all figure cells."""
    from pathlib import Path
    import re
    src=Path(__file__).with_name('flexible-layers.tex').read_text()
    letters={k:(int(w),*map(int,h.split(',')))
             for k,w,h in re.findall(r'([A-T])&([01])&([0-9,]+)',src)}
    assert letters==app._SWITCHES
    columns=re.findall(r'(\d+)&([A-T])&\\texttt\{([0-9]+)\}',src)
    assert sorted((int(i),k,c) for i,k,c in columns)==list(zip(range(52),app._WORD,app._DIGITS))
    assert ','.join(map(str,app._EVENTS)) in src
    stripes=[line for line in src.splitlines() if r'\fill[teal]' in line and 'rectangle' in line]
    assert len(stripes)==18
    for row,line in enumerate(stripes):
        expected=[(letters[k][0]+sum(h in letters[k][1:] for h in app._EVENTS[:row]))%2
                  for k in app._WORD]
        cells=[0]*52
        for rect in re.findall(r'\((\d+),(\d+)\) rectangle \((\d+),(\d+)\)',line):
            a,b,c,d=map(int,rect)
            assert 0<=a<c<=52 and (b,d)==(17-row,18-row)
            for i in range(a,c):
                cells[i]+=1
        assert cells==expected
    print("Manuscript letters 20, strings 52, figure cells 936")



if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    symbolic()
    manuscript()
    stats=Counter()
    odd_scales(stats)
    original(stats)
    for key,value in sorted(stats.items()):
        print(key,value)
