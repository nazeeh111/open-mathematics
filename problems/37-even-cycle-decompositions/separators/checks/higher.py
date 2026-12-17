"""Additional rank lists. Costs use units of one twentieth. Orders are doubled."""
from collections import namedtuple
from math import isqrt

Piece=namedtuple("Piece","s b L")
Group=namedtuple("Group","parts lam gam b weight order isolated name")
symbols={
 (5,0,4,0):'A',(7,0,4,0):'B',(9,0,4,0):'C',(11,0,4,0):'H',
 (5,0,5,0):'D',(7,0,5,0):'U',(4,0,3,1):'E',(6,0,3,1):'F',
 (8,0,3,1):'G',(4,0,4,1):'W',(5,2,3,0):'P',(6,4,1,0):'R',
 (5,2,2,0):'J5',(7,2,2,0):'J7',(9,2,2,0):'J9',(11,2,2,0):'J11',
 (5,0,3,0):'T5',(7,0,3,0):'T7',(9,0,3,0):'T9',(11,0,3,0):'T11',
 (13,0,3,0):'T13'
}

def cost(z,gam):
    s,b,L=z
    if s==1:return 20 if gam else 48
    return 20*s+80*L+63*b-280


def make(parts,lam,gam):
    b=sum(z.b for z in parts)
    w=140*(lam+gam-1)+sum(cost(z,gam) for z in parts)
    name=str((parts,lam,gam))
    if len(parts)==1:name=symbols.get((*parts[0],lam),name)
    if not (lam or gam):
        if parts==(Piece(1,4,0),Piece(3,4,1)): name="Y"
        if parts==(Piece(1,4,0),Piece(1,4,0),Piece(2,4,1)): name="Z"
    return Group(parts,lam,gam,b,w,sum(2*z.s+z.L for z in parts),
                 any(z.s==1 for z in parts),name)


def universe():
    # The residual budget after the only possible negative group is
    # at most 8, so q<=15. Thus s<=17 and s+4L<=29.
    simple=[]
    many=[Piece(1,4,0)]
    for s in range(2,18):
        for b in range(0,2*s+3,2):
            for L in range((29-s)//4+1):
                z=Piece(s,b,L)
                if cost(z,0)>300:continue
                old=2*s-b//2-L
                if old>min(2*s-3,s*(s-1)//2):continue
                if b>=4:many.append(z)
                if s>=4:simple.append(z)
    def collections(cap,gam,parts=(),start=0):
        if len(parts)>=2 and sum(z.s for z in parts)>=4:yield parts
        for i in range(start,len(many)):
            q=cost(many[i],gam)
            if q<=cap:yield from collections(cap-q,gam,parts+(many[i],),i)
    for lam in (0,1):
        for z in simple:
            if z.b<=2 and (z.s-lam)%2==0:continue
            g=make((z,),lam,0)
            if g.weight<=160 and lam<=z.s-z.b//2+1:yield g
        for gam in range(2-lam):
            for parts in collections(300-140*(lam+gam),gam):
                if lam<=sum(z.s-z.b//2+1 for z in parts):yield make(parts,lam,gam)


def old(s):
    if s<=2:return s*(s-1)//2
    return min(2*s-4,isqrt(s*s*(s-1))//2)


def hex_ok(g,marks):
    for z in g.parts:
        s,b,L=z
        e=2*s-b//2-L
        if s in (4,5) and e>=2*s-3:return False
        if not marks and s==2 and b==4 and L==1:return False
        if e<=old(s):continue
        if g.lam and e<=old(s)+marks:continue
        if not any(e<=old(i)+old(s-i)+min(marks,2*i,2*s//3)
                   for i in range(1,s//2+1)):return False
    return True


def keep(g,n,t,mode):
    if mode=='sign':
        if not all(2*z.s-z.b//2-z.L<=z.s*z.s//4 for z in g.parts):
            return False
        if n%2==0:return g.weight>=0 or g.name=='T7'
        return g.weight>=0 and g.name not in ('T9','T11')
    if mode=='hex':return g.weight>=0 and hex_ok(g,6-2*t)
    if mode=='square':
        return g.weight>=0 and all(g.lam or ((z.s<3 or z.b+2*z.L>=8)
               and 2*z.s-z.b//2-z.L<=z.s*z.s//4) for z in g.parts)
    if g.weight<0:
        if n==23 and t==0:return bool(g.b)
        return n==24 and t<=1 and g.name=='T5'
    if n in (23,25) and not g.b and g.parts[0].L==3:
        if (5 if n==23 else 7)<=g.parts[0].s<=11:return False
    if not g.lam or n in (24,30) or (n==23 and t==2):
        return all(2*z.s-z.b//2-z.L<=z.s*z.s//4 for z in g.parts)
    return True


def residual(items,n,t,mode):
    pool=[g for g in items if keep(g,n,t,mode)]
    pool.sort(key=lambda g:g.weight)
    results=set()
    def finish(cap,left,cross,small,word,first=4):
        if left==0:
            results.add(''.join(sorted(word)))
            return
        if cross and cap>=left*(10 if small else 70):
            results.add(''.join(sorted(word))+'x'+str(left))
        for j in range(first,left+1):
            k=20*(4*j-14)
            if k>cap:break
            finish(cap-k,left-j,cross,small,word+['Q' if j==4 else 'S'+str(j)],j)
    def bags(cap,left,first,group):
        b=sum(g.b for g in group)
        reduced=cap
        small=any(g.isolated for g in group)
        if not small:reduced-=7*b
        if reduced>=0 and all(2*g.b<=b for g in group):
            finish(reduced,left,b,small,[g.name for g in group])
        for i in range(first,len(pool)):
            h=pool[i]
            if h.weight>cap:break
            if h.order>left or (h.weight<0 and group):continue
            bags(cap-h.weight,left-h.order,i,group+[h])
    bags(20*(n+2*t-(28 if n%2==0 else 21)),2*n-3*t,0,[])
    return sorted(results)


def main():
    if not __debug__:raise ValueError("run without -O")
    items=list(universe())
    print("groups",len(items))
    for mode,requests in [('ordinary',[(30,0),(25,0),(23,0),(23,1),(23,2),
                                       (24,0),(24,1),(24,2),(24,3)]),
                          ('square',[(25,0),(25,1),(23,2)]),
                          ('hex',[(23,i) for i in range(4)]),
                          ('sign',[(k,0) for k in (19,21,23,25,26,27,28)]+
                                  [(k,t) for k in (19,21) for t in (1,2)])]:
        for n,t in requests:
            print(mode,n,t,*residual(items,n,t,mode))
if __name__=='__main__':main()
