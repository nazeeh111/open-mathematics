"""Generate the small table of paths for two closed triangles."""
from itertools import combinations,permutations
from functools import cache

shapes=[
    "04 05 06 14 15 16 25 26 35 36",
    "04 05 06 14 15 16 24 26 35 36",
    "03 04 06 14 15 16 24 25 26 35",
]

def attachments(E):
    d=[v for v in range(7) for k in range(4-sum(v in e for e in E))]
    keys=set()
    for x in set(permutations(d)):
        a=tuple(sorted(tuple(sorted(x[2*i:2*i+2])) for i in range(4)))
        if all(u!=v and (u,v) not in E for u,v in a):
            keys.add(a)
    return sorted(keys)

def solve(E,A):
    links=list(E)+[(v,j+7) for j,p in enumerate(A) for v in p]
    adj=[[]for _ in range(11)]
    for i,(x,y) in enumerate(links):
        adj[x].append((y,1<<i));adj[y].append((x,1<<i))
    def paths(v,t,allowed,m):
        if v==t:
            yield [v],m
            return
        for w,b in adj[v]:
            if w in allowed and m&b:
                for h,e in paths(w,t,allowed-{w},m^b):
                    yield [v]+h,e
    @cache
    def cycles(m):
        if not m:return []
        b=m&-m
        x,y=links[b.bit_length()-1]
        for P,c in paths(x,y,set(range(11))-{x},m^b):
            if len(P)%2==0 and (extra:=cycles(c)) is not None:
                return [P+[x]]+extra
    def find(x,y,extra_end=None,parity=None):
        ok=set(range(7))|{y}
        for P,c in paths(x,y,ok,(1<<18)-1):
            if parity is not None and (len(P)-1)%2!=parity:
                continue
            for Q,d in paths(x,y,ok|{extra_end},c):
                if extra_end is not None and extra_end not in Q:
                    continue
                if (extra:=cycles(d)) is not None:
                    visits={}
                    for h in [P,Q,*extra]:
                        it=h if h[0]!=h[-1] else h+h[1:2]
                        for a,v,b in zip(it,it[1:],it[2:]):
                            if v<7:
                                L=sorted(w for w,_ in adj[v])
                                digit=(L.index(a)^L.index(b))-1
                                if visits.setdefault(v,digit)!=digit:raise ValueError('transition')
                    return str(sum(3**v*visits[v] for v in range(7)))
    def pair(x,y):
        normal=find(x,y)
        if normal is not None:return normal
        for end in range(7,11):
            if end in (x,y):continue
            u,v=(find(x,y,end,p) for p in [0,1])
            if u is not None and v is not None:return u+'/'+v
        raise ValueError('no route')
    return [pair(i,j) for i,j in combinations(range(7,11),2)]

for name,raw in zip('ABC',shapes):
    E=[tuple(map(int,w)) for w in raw.split()]
    for a in attachments(E):
        label=''.join('%d%d'%q for q in a)
        values=solve(E,a)
        print(name,'&',label,'&',' & '.join(map(str,values)),r'\\')
