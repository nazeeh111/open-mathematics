"""Six common folds with two independent odd parameters.

The default output uses a conservative scale justified in the paper. It is
a compact description. Use --check to check the marked boundary without
listing its grid cells. The examples in certificates use smaller scales.
With --separate-directions the four ideal edge directions are distinct.
Exact multiplicity in this variant is an eventual theorem for fixed d,e.
No threshold for excluding extra boxes is implied by the default scale.
"""
from argparse import ArgumentParser
from collections import defaultdict
import json


def parameters(d,e):
    if any(type(v) is not int or v<3 or v%2==0 for v in (d,e)):
        raise ValueError("expect two odd integers, each at least three")
    h = d*e
    return h,3*h*e


def marks(d,e):
    """Return midpoints, path types, and signed changes of half a square."""
    h,k = parameters(d,e)
    a,b = d//2,e//2
    mid = h//2
    out = []
    def left(row):
        j,t = divmod(row,d)
        side = (j-b)-e*(t-a)
        out.append((6*h*j,2*row,"A",1 if side>0 else -1))
    def right(row):
        j,t = divmod(row,d)
        side = (j-b)-e*(t-a)
        out.append((6*h*j+4*h-1-2*row,2*row,"D",1 if side<0 else -1))
    def chain(r,start,signs,offset=0,reverse=False):
        items = [(h*(start+i)+offset,2*r-1,"BC"[(start+i)%2],s)
                 for i,s in enumerate(signs)]
        out.extend(reversed(items) if reverse else items)
    left(0)
    chain(0,0,[-1,-1])
    right(0)
    for r in range(1,h):
        j,t=divmod(r,d)
        if t:
            chain(r,6*j+2,[-1,1,1 if t<=a else -1,-1,1],-2*r,True)
        else:
            chain(r,6*j+1,[-1 if j<=b else 1],-2*r)
        right(r)
    chain(h,6*(e-1)+1,[1,-1,-1,1],0,True)
    for r in range(h-1,0,-1):
        left(r)
        j,t=divmod(r,d)
        if t:
            chain(r,6*j,[-1 if t<=a else 1])
        else:
            chain(r,6*(j-1)+1,[1,-1,1 if j<=b else -1,1,-1],0,True)
    return out


def charts(d,e):
    h,k=parameters(d,e)
    # Names refer to which long side is re-paired. Here heights are
    # lattice parameters, not physical thicknesses.
    left=(k-3*h,h-1)
    right=(k,h-1)
    return [(k*d,1,*right),(k,d,*right),(3*h,h,*right),
            (1,k*d,*left),(d,k,*left),(h,3*h,*left)]


def shear(x,y,k):
    return x-k*y,x-(k-1)*y


def template(d,e,scale=None,*,separate=False):
    h,k=parameters(d,e)
    s=1024*h*k if scale is None else scale
    if type(s) is not int or s<2:
        raise ValueError("invalid scale")
    P=marks(d,e)
    # Odd integral displacements encode half-integral offsets.
    # Round to the nearest half-integer, breaking ties upward.
    # The optional perturbation is applied before the shear.
    den=(1<<20)*k*h
    extra=s if separate else 0
    tx=2*((s*k*den+2*extra)//(2*den))+1
    ty=2*(s*(k-1)+(2*extra)//den)+1
    return {"word":"".join(c if t<0 else c.lower() for _,_,c,t in P),
            "vectors":[shear(x,y,k) for x,y in [(0,0),(0,1),(h,1),(1-2*h,0)]],
            "charts":[(a,b,*shear(x,y,k)) for a,b,x,y in charts(d,e)],
            "scale":[s,2*s],"shift":[tx,ty]}


def check(d,e):
    """Exact check of the pairing lemma at the given parameters."""
    P=marks(d,e)
    h,k=parameters(d,e)
    n=len(P)
    if n!=8*h or sum(t for _,_,_,t in P)!=-4:
        raise ValueError("count")
    v=dict(zip("ABCD",[(0,0),(0,1),(h,1),(1-2*h,0)]))
    origin=(0,0)
    for i,(x,y,c,t) in enumerate(P):
        s=(-1)**i
        if (x-origin[0],y-origin[1])!=tuple(s*r for r in v[c]):
            raise ValueError(("closure",i,origin,P[i]))
        origin=2*x-origin[0],2*y-origin[1]
    if origin!=(0,0):
        raise ValueError("open")
    for a,b,u,w in charts(d,e):
        seen=defaultdict(list)
        fixed=set()
        for i,(x,y,c,t) in enumerate(P):
            X,Y=shear(x-u,y-w,k)
            r=(X%(2*a),Y%(2*b))
            q=(-X%(2*a),-Y%(2*b))
            key=min(r,q)
            if q==r:
                fixed.add(key)
            seen[key].append((i,c,t,r))
        if len(fixed)!=4:
            raise ValueError(("fixed",a,b))
        for key,group in seen.items():
            if key in fixed:
                if len(group)!=1 or group[0][2]!=-1:
                    raise ValueError(("marker",a,b,key,group))
            else:
                if len(group)!=2:raise ValueError(("pairing",a,b,key,group))
                (i,c,t,r),(j,f,l,q)=group
                if c!=f or t!=-l or ((i-j)%2==1)!=(r==q):
                    raise ValueError(("sign",a,b,key,group))
    return n


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("d",type=int)
    p.add_argument("e",type=int)
    p.add_argument("--check",action="store_true")
    p.add_argument("--scale",type=int,help="experimental scale, verify separately")
    p.add_argument("--separate-directions",action="store_true",
                   help="use the variant with exactly six targets at all sufficiently large scales")
    opt=p.parse_args()
    if opt.check:
        n=check(opt.d,opt.e)
        print(f"Verified {n} marked segments for each of six charts.")
    else:
        print(json.dumps(template(opt.d,opt.e,opt.scale,separate=opt.separate_directions),separators=(",",":")))
