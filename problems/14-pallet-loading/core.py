"""Residual solver for transposed tiles 2 by b with prescribed commutator transports."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from labeled import H,V,Twist,append,boundary,extend,need,points,sides,DIRECTIONS

D4=((0,1),(1,1),(0,-1),(1,-1))


@dataclass(frozen=True)
class Frame:
    u:int=1
    v:int=1

    def check(self,b):
        need(all(type(t)==int and 1<=t<b and t%2 for t in (self.u,self.v)))


def generator(d,frame=Frame()):
    return tuple((a,(x*(frame.u if a==0 else frame.v))%d) for a,x in D4)


def axis(g,d,frame=Frame()):
    """Index of a core edge or None. Positive and negative infinite rays."""
    if not g:return 0
    flip=g[0][0]
    for i,(a,x) in enumerate(g):
        if a!=((i%2)^flip) or x!=(D4[i%4][1]*(frame.u if a==0 else frame.v))%d:return
    return len(g)*(-1 if flip else 1)


def height(g,d,frame=Frame()):
    if not g:return 0
    flip=g[0][0]
    for i,(a,x) in enumerate(g):
        if a!=((i%2)^flip) or x!=(D4[i%4][1]*(frame.u if a==0 else frame.v))%d:return len(g)-i-1
    return 0


def abelian(g,b):
    return tuple(sum(x for i,x in g if i==d)%b for d in (0,1))


def connected(F):
    seen=set(F)
    while seen:
        u=seen.pop()
        todo=[u]
        group={u}
        while todo:
            x,y=todo.pop()
            for i,j in product((-1,0,1),repeat=2):
                p=x+i,y+j
                if p in seen:
                    seen.remove(p);group.add(p);todo.append(p)
        yield group


class Decisions:
    """Integral difference and parity requirements, with distinguished root None."""
    def __init__(self):
        self.bounds=[]
        self.parity=defaultdict(list)
        self.parity[None]=[]

    def relate(self,u,v,lo,hi,p=None):
        self.bounds.extend(((u,v,hi),(v,u,-lo)))
        if p is not None:
            self.parity[u].append((v,p%2))
            self.parity[v].append((u,p%2))

    def equal(self,u,v,value):self.relate(u,v,value,value,value)

    def solve(self):
        bit={}
        for u in self.parity:
            if u in bit:continue
            bit[u]=0
            todo=[u]
            while todo:
                x=todo.pop()
                for y,p in self.parity[x]:
                    b=bit[x]^p
                    if y in bit:
                        if bit[y]!=b:return
                    else:
                        bit[y]=b
                        todo.append(y)
        E=[(u,v,(w+bit[u]-bit[v])//2) for u,v,w in self.bounds]
        z=dict.fromkeys(bit,0)
        for _ in range(len(z)):
            changed=False
            for u,v,w in E:
                if z[v]>z[u]+w:
                    z[v]=z[u]+w
                    changed=True
            if not changed:
                return {x:2*(z[x]-z[None])+b for x,b in bit.items()}


class Charts:
    """Offsets of the four corners are encoded in two chart edge indices."""
    def __init__(self,F,b,fa,fb,ta,tb,frame=Frame()):
        self.frame=frame
        self.u,self.v=frame.u,frame.v
        self.F,self.b,self.fa,self.fb,self.ta,self.tb=F,b,fa,fb,ta,tb
        p=min(boundary(F))
        X,Y=abelian(fb[p],b)
        self.ox,self.oy=(p[0]-X)%b,(p[1]-Y)%b
        self.c=(len(fa[p])-p[0]-p[1]+self.ox+self.oy)%2
        self.system=Decisions()
        self.chambers=set(( (x-self.ox)//b,(y-self.oy)//b ) for x,y in F
                          if (x-self.ox)%b>=self.u and (y-self.oy)%b>=self.v)
        self.ref={q:(self.ox+b*q[0]+self.u,self.oy+b*q[1]+self.v) for q in self.chambers}

    def valid(self):
        for p in boundary(self.F):
            if (len(self.fa[p])-p[0]-p[1]+self.ox+self.oy)%2!=self.c:return False
            if abelian(self.fb[p],self.b)!=((p[0]-self.ox)%self.b,(p[1]-self.oy)%self.b):return False
        return True

    def chi(self,p):return 1-2*((p[0]+p[1]+self.c)%2)

    def value(self,q,p,t):
        x,y=self.ref[q]
        m=(p[0],y)
        f=self.fa if t is self.ta else self.fb
        i=axis(f[p],t.a,self.frame)
        if i is None:return None
        return i-4*(t.segment((x,y),m)+t.segment(m,p))

    def known(self,q,p):
        U=self.value(q,p,self.ta)
        K=self.value(q,p,self.tb)
        return U,K

    def equal(self,p,q,u,w):
        x=self.chi(p)*u-w
        if x%2:return False
        self.system.equal(None,(q,p),x//2)
        return True

    def exposed(self,q,p,r,axis_,bit):
        # For horizontal edges p is left, for vertical p is bottom.
        x=self.ox+p[0]*self.b+(self.u if axis_==H else self.u*bit)
        y=self.oy+p[1]*self.b+(self.v if axis_==V else self.v*bit)
        if (x,y) not in self.fa:return False
        U,K=self.known(q,(x,y))
        if U is None or K is None:return False
        U-=(U-axis_)%2
        K-=(K-axis_)%2
        return self.equal(p,q,U,K) and self.equal(r,q,U,K)

    def glue(self,q,z,p,r):
        U=4*self.ta.segment(self.ref[q],self.ref[z])
        K=4*self.tb.segment(self.ref[q],self.ref[z])
        for v in (p,r):
            self.system.equal((q,v),(z,v),(self.chi(v)*U-K)//2)

    def hole(self,q,p,ax,ay,v):
        if v not in self.fa:return False
        U,K=self.known(q,v)
        if U is None or K is None:return False
        chi=self.chi(p)
        num=chi*U-K+(1-chi)//2
        if num%2:return False
        t=num//2
        self.system.equal(None,(q,p),t)
        for w in (ax,ay):self.system.relate(None,(q,w),-K-1-t,-K+2-t)
        return True

    def solve(self):
        if not self.valid() or not self.chambers:return
        b=self.b
        E=self.system
        for q in self.chambers:
            i,j=q
            P=((i,j),(i+1,j),(i+1,j+1),(i,j+1))
            E.relate((q,P[0]),(q,P[2]),-1,1,1)
            E.relate((q,P[1]),(q,P[3]),-1,1,1)
            x,y=self.ref[q]
            for side in range(4):
                p,r=P[side],P[(side+1)%4]
                p,r=sorted((p,r))
                d=side%2
                E.parity[q,p].append(((q,r),d))
                E.parity[q,r].append(((q,p),d))
                dx,dy=((0,-1),(1,0),(0,1),(-1,0))[side]
                z=i+dx,j+dy
                strip=(x-(dx<0)*self.u+(dx>0)*(b-self.u),y-(dy<0)*self.v+(dy>0)*(b-self.v))
                filled=strip in self.F
                if filled and z in self.chambers:self.glue(q,z,p,r)
                else:
                    bit=int(side in (0,3))^int(filled)
                    if not self.exposed(q,p,r,d,bit):return
            for s,p in enumerate(P):
                dx,dy=1-2*int(p[0]==i+1),1-2*int(p[1]==j+1)
                x=self.ox+b*p[0]
                y=self.oy+b*p[1]
                # The chamber is to the right of the narrow square if dx=1.
                v=x+(dx==1)*self.u,y+(dy==1)*self.v
                if ((x,y) not in self.F and (x+(self.u if dx==1 else -1),y) in self.F and (x,y+(self.v if dy==1 else -1)) in self.F
                   and not self.hole(q,p,P[(s-1)%4],P[(s+1)%4],v)):
                    return
        z=E.solve()
        if z is None:return
        out=[]
        for q in self.chambers:
            i,j=q
            P=((i,j),(i+1,j),(i+1,j+1),(i,j+1))
            w=[-z[q,p]-z[q,P[(k+1)%4]] for k,p in enumerate(P)]
            bottom,right,top,left=[(v//2%2)^(d%2) for d,v in enumerate(w)]
            x=i*b+self.ox+self.u*left
            y=j*b+self.oy+self.v*bottom
            W=b+self.u*(right-left)
            Ht=b+self.v*(top-bottom)
            if W==b and Ht%2==0:
                out.extend((x,y+2*t,b,2) for t in range(Ht//2))
            elif Ht==b and W%2==0:
                out.extend((x+2*t,y,2,b) for t in range(W//2))
            else:return
        if len(out)*2*b!=len(self.F) or {v for t in out for v in points(t)}!=self.F:return
        sk=sides(out)
        for m,f,tw in [(2,self.fa,self.ta),(b,self.fb,self.tb)]:
            if extend(sk,{p:f[p] for p in boundary(self.F)},m,tw) is None:return
        return out


def core(F,b,fa,fb,ta,tb,frame=Frame()):
    out=[]
    for group in connected(F):
        T=Charts(group,b,fa,fb,ta,tb,frame).solve()
        if T is None:return
        out.extend(T)
    return out
