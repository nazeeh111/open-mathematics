def seven_height(t):
    if t==2:return 1
    if t==4:return 2
    m,r=divmod(t-6,12)
    return 2*m+2+r//4

SEVEN_CYCLE=(
    ('--ABA--',(8,4,2),(3,4,5)),
    ('-ABABU-',(15,9,7,5,5),(8,7,6,5,5)),
    ('--ABA--',(14,10,6),(9,10,11)),
    ('-UBABA-',(15,15,13,11,5),(15,15,14,13,12)))
SEVEN_END={
    4:(
        ('--A----',(4,),(3,)),
        ('----A--',(2,),(4,)),
        ('--UBUBU',(4,4,4,4,4),(4,4,4,4,4)),
    ),
    6:(
        ('--ABA--',(6,4,2),(3,4,5)),
        ('---A-BU',(5,6,6),(6,5,5)),
        ('--UBU--',(6,6,6),(6,6,6)),
    ),
    8:(
        ('--ABA--',(6,4,2),(3,4,5)),
        ('A-BA---',(0,7,5),(8,7,6)),
        ('U--BUBU',(0,8,8,8,8),(8,6,6,8,8)),
    ),
    10:(
        ('--ABA--',(6,4,2),(3,4,5)),
        ('---A---',(5,),(6,)),
        ('-AB--U-',(9,7,1),(7,8,8)),
        ('--A-BA-',(8,9,1),(10,9,8)),
        ('-UBU-BU',(9,9,9,10,10),(10,10,10,8,8)),
    ),
    12:(
        ('--ABA--',(8,4,2),(3,4,5)),
        ('A-BABU-',(0,9,7,5,5),(8,7,6,5,5)),
        ('U--BA--',(0,10,6),(8,8,9)),
        ('A---BA-',(0,11,5),(12,11,10)),
        ('U----BU',(0,12,12),(12,10,10)),
    ),
    14:(
        ('--ABA--',(8,4,2),(3,4,5)),
        ('-ABABU-',(13,9,7,5,5),(8,7,6,5,5)),
        ('--ABA--',(12,10,0),(9,10,11)),
        ('-UB-U--',(11,11,0),(11,11,11)),
        ('--ATA--',(10,10,6),(11,11,11)),
        ('-A--BA-',(11,13,5),(14,13,12)),
        ('-UBU-BU',(13,13,13,14,14),(14,14,14,12,12)),
    ),
    16:(
        ('--ABA--',(8,4,2),(3,4,5)),
        ('-ABABU-',(15,9,7,5,5),(8,7,6,5,5)),
        ('-U-BA--',(15,10,6),(8,8,9)),
        ('--A-BA-',(14,11,5),(12,11,10)),
        ('---A---',(13,),(13,)),
        ('A--BA--',(0,16,12),(16,15,14)),
        ('U-B-UBU',(0,15,16,16,16),(16,14,14,16,16)),
    ),
}

def seven_row(t,j):
    if j==0:return [(2,'U',0,2),(3,'B',0,2),(6,'U',-t,0)]
    if j==1:
        return [(0,'U',0,3),(1,'B',0,3),(3,'A',-3,2),
                (4,'B',-1,1),(6,'A',-t,0)]
    m=max(0,(t-6)//12)
    c=min(m,(j-2)//4)
    d=12*c
    u=j-2-4*c
    table=SEVEN_CYCLE if c<m else SEVEN_END[t-d]
    pattern,ks,ls=table[u]
    cols=[i for i,x in enumerate(pattern) if x!='-']
    assert len(cols)==len(ks)==len(ls)
    items=[]
    for i,k,l in zip(cols,ks,ls):
        if k:k+=d
        if c and u==0 and i==4:k=d
        items.append((i,pattern[i],-k,l+d))
    return items

def seven_tags(t,j):
    if j==0:return []
    if j==1:return [(2,0),(4,0),(6,-t),(7,1-t)]
    c=min(max(0,(t-6)//12),(j-2)//4)
    d=12*c
    r=d if c else 2
    E={(0,0),(3,-d-3),(4,-r),(5,1-r)}
    for z in range(2+4*c,j):
        for i,a,K,L in seven_row(t,z):
            h=int(a in 'BT')
            E^={(i,K+h),(i+1,K+1-h)}
    return sorted(E)

# Each displayed row is (pattern, values of -K, values of L).
INITIAL=(('U-B--U',(0,1,None),(2,2,0)),
         ('A--B-A',(0,2,None),(2,1,0)),
         ('UB-A--',(0,0,3),(2,2,3)))
CYCLE=(('--ABU-',(6,4,4),(4,3,3)),
       ('-ABA--',(11,7,5),(5,6,7)),
       ('--ABA-',(10,8,4),(10,9,8)),
       ('-UBA--',(11,11,9),(10,10,11)))
FINAL={
    3:(('---UBU',(3,3,3),(3,3,3)),),
    5:(('--A---',(4,),(4,)),
       ('-A----',(5,),(5,)),
       ('-UBUBU',(5,5,5,5,5),(5,5,5,5,5))),
    7:(('--A-BU',(4,7,7),(4,3,3)),
       ('A-B--A',(0,5,7),(5,6,7)),
       ('U--B-U',(0,6,7),(5,5,7))),
    9:(('--A---',(4,),(4,)),
       ('-AB--U',(9,5,9),(5,6,6)),
       ('--AB-A',(8,6,9),(8,7,6)),
       ('-UBA--',(9,9,7),(8,8,9)),
       ('---UBU',(9,9,9),(9,9,9)))}

def oddrow(t,j):
    cycles=(t-3)//8
    if j<3:
        pattern,ks,ls=INITIAL[j]
        shift=0
    else:
        block,slot=divmod(j-3,4)
        if block<cycles:
            pattern,ks,ls=CYCLE[slot]
        else:
            block=cycles
            pattern,ks,ls=FINAL[t-8*cycles][j-3-4*cycles]
        shift=8*block
    items=[(i,c) for i,c in enumerate(pattern) if c!='-']
    assert len(items)==len(ks)==len(ls)
    return [(i,c,-(t if x is None else x+shift if x else 0),y+shift)
            for (i,c),x,y in zip(items,ks,ls)]

def oddtags(t,j):
    if j<3:
        return [[],[(0,0),(1,1),(2,0),(3,-1),(5,-t),(6,1-t)],
                [(2,0),(4,-2)]][j]
    block=min((j-3)//4,(t-3)//8)
    y=3+4*block
    flips={(0,0),(3,-3-8*block)}
    for r in range(y,j):
        for i,c,k,l in oddrow(t,r):
            h=int(c=='B')
            flips^={(i,k+h),(i+1,k+1-h)}
    return sorted(flips)

def row(t,j):
    """Each record gives a column, type and labels K,L in this order."""
    if t%2 and t>1:return oddrow(t,j)
    if t==1:
        return [[(0,'U',0,0)],
                [(0,'A',0,0),(2,'B',-1,1),(3,'U',-1,1)],
                [(0,'U',0,0),(1,'B',0,0),(3,'A',-1,1)],
                [(3,'U',-1,1)]][j]
    a0=t if t%4==2 else t-2
    if j==0:return [(0,'U',0,2),(1,'B',0,2),(4,'U',-t,0)]
    if j<a0:
        if j%4==1:
            l=(0,'A',0,j+1) if j==a0-1 else (1,'A',-j-2,j+1)
            r=(4,'A',-t,j-1) if j==1 else (3,'A',-j+2,j-1)
            return [l,(2,'B',-j,j),r]
        if j%4==3:return [(1,'U',-j,j),(2,'B',-j,j),(3,'U',-j,j)]
        return [(2,'A',-j,j+(1 if j%4==2 else -1))]
    if a0==t:return [(0,'U',0,t),(3,'B',-t,t-2),(4,'U',-t,t-2)]
    return [[(0,'U',0,a0)],[(2,'A',-a0,a0)],[(4,'U',-t,a0)],
            [(0,'A',0,t),(2,'B',1-t,t-1),(4,'A',-t,a0)],
            [(0,'U',0,t),(3,'B',-t,t),(4,'U',-t,t)]][j-a0]

def tags(t,j):
    if t%2 and t>1:return oddtags(t,j)
    if t==1:
        z=set()
        for k in range(j):
            for i,c,u,v in row(t,k):
                h=int(c=='B')
                z^={(i,u+h),(i+1,u+1-h)}
        return sorted(z)
    n=t if t%4==2 else t-2
    l,r=(0,0),(5,1-t)
    if j==0:return []
    if j==1:return [l,(2,0),(4,-t),r]
    if j<n:
        if j%4==2:return [l,(1,-j-1),(2,-j),(3,1-j)]
        if j%4==3:return [l,(1,-j)]
        if j%4==0:return [l,(4,2-j)]
        return [l,(2,1-j),(3,2-j),(4,3-j)]
    if j==n:return [(1,1),(3,1-n)]
    if n==t:return [l,r]
    return [[l,(3,1-n)],[l,(2,-n)],[l,(2,-n),(4,-t),r],
            [(1,1),(3,1-t)],[l,r]][j-n-1]

def column(t,i):
    if i==0:return [(0,'U',0,0),(1,'A',0,0),(2,'U',0,0)]
    def records(spec):
        return [(j,c,-k,k) for j,c,k in spec]
    if t%2==0:
        n=i//2
        if i%4==0:return records([(0,'U',n),(1,'A',n),(2,'U',n)])
        return records([(3-i%4,'B',(i+1)//2 if i%4==3 else n)])
    if i==t+2:
        s=int(t%4==1)
        return [(j+s,c,-t,t-1+s) for j,c in enumerate('UAU')]
    if i==t+1 and t%4==3:return [(2,'B',-t,t-1)]
    if i%4==3:return records([(0,'B',i-1),(2,'A',i),(3,'U',i)])
    if i%4==0:return records([(0,'U',i-2),(1,'A',i-2),(3,'B',i-1)])
    return records([(3-i%4,'B',1 if i==2 else i-1)])

def widetags(t,i):
    if not i:return []
    if i==(t+3 if t%2 else 2*t+1):return [(0,0),(3+t%2,t-1)]
    if t%2 and i==t+2 and t%4==3:
        return [(0,0),(0,t-1),(3,t-2),(4,t-1)]
    if t%2 and i%4==0:return [(0,0),(0,i-2),(2,i-2),(4,i-2)]
    if t%2:k=i-2
    else:k=i//2-(i%4 in (1,2))
    return [(0,0),((-i)%4,k)]

if not __debug__: raise RuntimeError("Enable assertions")

def verify(t,wide,seven=False):
    e=t%2
    if wide:p,q=((t+1)//2 if e else t-1),1
    elif seven:p,q=2,seven_height(t)
    elif t==1:p,q=1,1
    elif e:p,q=2,(t+4)//4
    else:p,q=1,t//2+int(t%4==0)
    X,Y=2*p+3-e,2*q+1+e
    d=t+3-e
    s=d+2
    R,S=(s*X+1-t)//2,(d*Y+t-1)//2
    if wide:R,S,Y=S,R,X
    def marks(j):
        if wide:return [(d*i+b)//2 for i,b in widetags(t,j)]
        P=seven_tags(t,j) if seven else tags(t,j)
        return [(s*i+b)//2 for i,b in P]
    def rects(j):
        if j<0 or j>=Y:return []
        out=[]
        F=column if wide else seven_row if seven else row
        for i,c,K,L in F(t,j):
            assert -t<=K<=0<=L<=t
            h,v=int(c in 'BT'),int(c in 'UB')
            a,b=(j,i) if wide else (i,j)
            x=s*a+K+h
            y=d*b+L+v-1
            assert x%2==y%2==0
            x//=2
            y//=2
            u,z=x+(s+1)//2-h,y+(d+1)//2-v
            if wide:x,y,u,z,h,v=y,x,z,u,v,h
            assert 0<=x<u<=R and 0<=y<z<=S
            out.append((x,y,u,z,h,v))
        return out
    assert marks(0)==[] and marks(Y)==[0,R]
    mass=0
    for j in range(Y+1):
        P=marks(j)
        assert sorted(set(P))==P and len(P)%2==0
        A,C=rects(j-1),rects(j)
        if j<Y:
            E=set(P)
            for x,y,u,z,h,v in C:
                assert not any(x<r<u for r in P)
                assert v==(1-wide)^sum(r<=x for r in P)%2
                E^={x,u}
                mass+=(-1)**(h+v)
            assert sorted(E)==marks(j+1)
        events={g[3] for g in A}|{g[1] for g in C}
        if j==0:assert min(events)==0
        if j==Y:assert max(events)==S
        for y in events:
            B=[g for g in A+C if g[1]<y<=g[3]]
            D=[g for g in A+C if g[1]<=y<g[3]]
            for on,inside in [(B,y>0),(D,y<S)]:
                end,bit=0,wide
                for x,_,u,_,h,_ in sorted(on):
                    assert x>=end and h==bit
                    bit^=1
                    end=u
                assert (bit!=wide)==inside
            for k,x in enumerate(P):
                if x==0 or x==R or y==0 or y==S:continue
                if any(g[0]<x<g[2] for g in B+D):continue
                if any(a<=x<=c and b<y<d1 for a,b,c,d1,h,v in A+C):
                    continue
                lo=wide^sum(g[2]<=x for g in B)%2
                hi=wide^sum(g[2]<=x for g in D)%2
                assert (hi-lo)*(2*(k%2)-1)*(1-2*wide)>=0
    assert mass==t-1
    return Y+1

print(sum(verify(t,w) for w in (0,1) for t in range(1,82)))
print(sum(verify(t,0,True) for t in range(4,65,2)))
