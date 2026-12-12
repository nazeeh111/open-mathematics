"""Check the sign phase ledgers, including the unique modular survivor.

Default checks do not regenerate an absent witness from a zero count.
The --phases replay regenerates every search, input and transcript.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path

from check_pair import all_lags
from classified import axis,blocks,decode
from lift import check,demand,project

E=Path(__file__).resolve().parents[1]/'evidence'
FIRST='37bd0242b01be5b4065368de531c14f8a17406d2efa16f423adb6c576d9a2d74'


def nums(line,tag):
    label,*v=line.split()
    demand(label==tag and all(item.isdigit() for item in v))
    return list(map(int,v))


def compare_graph():
    main=blocks('graph6-search.txt')
    other=blocks('graph6-alternate.txt')
    demand(len(main)==len(other)==22)
    tally=Counter()
    for a,b in zip(main,other):
        s,t,w=a.splitlines()
        r,u,z=b.splitlines()
        demand(s==r and z==w and t.split()[2:]==u.split()[2:])
        n,m,c,f,d=nums(s,'size')
        _,raw,normal,consistent,assign,kept,hits=nums(t,'result')
        ranks=nums(w,'ranks')
        demand(n<=37 and m<=37 and c<=n and f<=m and d<=m)
        demand(normal<=raw<=3*normal and hits<=kept<=assign and consistent<=assign)
        demand(len(ranks)==d+1 and sum(ranks)==3**f*normal)
        tally.update(dict(enumerate([raw,normal,consistent,assign,kept,hits])))
    totals=[tally[i]for i in range(6)]
    demand(totals==[64571967,21555769,26239247,37340785,649692,0])
    print('graph sign tests, both methods',*totals)


def rank(cols):
    # Column reduction in F3. No pivots shared with the phase code.
    pivots={}
    for column in cols:
        v=[x%3 for x in column]
        for j in range(len(v)-1,-1,-1):
            if not v[j]:continue
            if j not in pivots:
                pivots[j]=[a*v[j]%3 for a in v]
                break
            v=[(a-v[j]*b)%3 for a,b in zip(v,pivots[j])]
    return len(pivots)


def odd_orbits(b):
    # d=1..18, h=0,1. The coefficient of a phase at (t,j) is
    # R(t,j)*(R(t-h,j-d)-R(t+h,j+d)). Build columns on pairs of sites.
    def at(t,j):return b[(37*t+75*j)%111]
    def deriv(t,j,h,d):return at(t,j)*(at(t-h,j-d)-at(t+h,j+d))
    def column(t,j):
        return [deriv(t,j,h,d)-deriv(t,-j,h,d)
                for h in range(2)for d in range(1,19)]
    cols=[]
    fixed=[]
    for t in range(3):
        for j in [2**i for i in range(6)]:
            if abs(at(t,j))==3:continue
            orbit=[column(t,j*k) for k in (1,10,26)]
            cols.extend(orbit)
            fixed.append([sum(x)for x in zip(*orbit)])
    dim=len(cols)-rank(cols)
    h=len(fixed)-rank(fixed)
    # Odd vectors fixed by negation, or by a generator of H6, are zero.
    raw=(3**dim-1)+2*(3**h-1)
    demand(raw%6==0)
    return dim,raw//6


def survivor(lines):
    demand(len(lines)==3 and lines[0].startswith('congruence '))
    y=list(map(int,lines[0].split()[1:]))
    demand(y==[-11,-7,5,1,1,7,-1,7,-1])
    words=[]
    for s in lines[1:]:
        demand(len(s)==333 and set(s)=={'+','-'})
        words.append([1 if c=='+'else -1 for c in s])
    a,b=words
    demand(sum(a)==sum(b)==1 and all(a[i]==a[64*i%333]for i in range(333)))
    demand(all(project(u,111)==decode(t)for u,t in zip(words,axis()[8])))
    x=project(a,9)
    check(x,y)
    real=project(b,9)
    demand(real==[-17,-1,17,1,-5,1,5,7,-7] and real!=y)
    demand(all((r-s)%3==0 for r,s in zip(real,y)))
    v=all_lags(a,b)
    demand(v[0]==666 and all((s+2)%3==0 for s in v[1:]))
    demand(v[1]==10 and sum(s!=-2 for s in v[1:])==264)
    print('unique modular hit fails the requested margin and 264 lags')


def plants():
    lines=(E/'axis6-plant.txt').read_text().splitlines(keepends=True)
    demand(len(lines)==36)
    out={}
    for a,b in zip(lines[::2],lines[1::2]):
        i,d,n,m=nums(a,'size')
        k,f=nums(b,'planted')
        demand(k==i and f<=11 and n<=m)
        out[k]=a+b
    demand(set(out)==set(range(18)))
    return out


def compare_odd():
    main=blocks('axis6-odd.txt')
    probe=blocks('axis6-probe.txt')
    demand(len(main)==len(probe)==18)
    tests=plants()
    inputs=(E/'axis6-first.txt').read_text().splitlines()
    demand(inputs[:2]==['graph 36 axis64 0','axis304 22 90']and len(inputs)==20)
    labels=sum(axis(),())
    totals,secondary=Counter(),Counter()
    for i,(a,b) in enumerate(zip(main,probe)):
        h,v,r=a.splitlines()
        g,*middle,u,w=b.splitlines()
        demand(h==g==tests[i].splitlines()[0] and r==w)
        k,p,n=nums(inputs[2+i],'rows')
        j,d,q,m=nums(h,'size')
        mainrow=nums(v,'totals')
        otherrow=nums(u,'totals')
        demand(mainrow[:4]+mainrow[5:]==otherrow[:4]+otherrow[5:])
        l,nrep,consistent,guess,projected,exact,margins,hits=mainrow
        ranks=nums(r,'ranks')
        demand(len(ranks)==12 and sum(ranks)==nrep)
        demand(i==k==j==l and p>=n==q and m>=n)
        demand((d,nrep)==odd_orbits(decode(labels[i^1])))
        demand(consistent<=nrep*m and consistent<=guess<=81*consistent)
        demand(hits<=margins<=exact<=min(projected,otherrow[4]))
        demand(len(middle)==3*exact)
        if middle:
            demand(i==16 and exact==1)
            survivor(middle)
        totals.update(dict(enumerate([p,n,nrep,consistent,guess,projected,exact,margins,hits])))
        secondary['projected']+=otherrow[4]
    z=[totals[j] for j in range(9)]
    demand(z==[2277666,12590,4602,9090097,50105137,1412876,1,0,0])
    demand(secondary['projected']==1224474)
    print('axis, odd part nonzero',*z)


def compare_even():
    data=blocks('axis6-even.txt')
    demand(len(data)==18)
    totals=Counter()
    for i,text in enumerate(data):
        size,values,dist=text.splitlines()
        j,m,d=nums(size,'size')
        k,visits,ok,assign,hits=nums(values,'totals')
        ranks=nums(dist,'ranks')
        demand(i==k==j and len(ranks)==m+1 and sum(ranks)==visits)
        demand(d<=18 and visits<=3**d-1<=visits*3)
        demand(ok<=visits and ok<=assign and hits==0)
        totals.update(dict(enumerate([3**d-1,visits,ok,assign,hits])))
    counts=[totals[j] for j in range(5)]
    demand(counts==[770589432,256923396,22965,68943,0])
    print('axis, even phases',*counts)


def verify():
    compare_graph()
    compare_odd()
    compare_even()


def verify_first(data):
    demand(sha256(data).hexdigest()==FIRST)
    profiles={}
    rows=[]
    for line in data.decode().splitlines():
        if line.startswith('profile '):
            i,*a=map(int,line.split()[1:])
            x,m,y=a[:9],a[9],a[10:]
            demand(i==len(profiles) and len(y)==9*m)
            demand(all(u%12 in (1,11)for u in x))
            demand(all([x[(u*r+s)%9]for r in range(9)]>=x
                       for u in (1,4,7)for s in (0,3,6)))
            seen=set()
            for j in range(m):
                v=y[9*j:9*j+9]
                check(x,v)
                demand(all(v[z:]+v[:z]>=v for z in (3,6)))
                seen.add(tuple(v))
            demand(len(seen)==m)
            profiles[i]=x,m
        else:
            row=tuple(map(int,line.split()))
            demand(len(row)==5)
            rows.append(row)
    demand(len(profiles)==22 and sum(m for x,m in profiles.values())==90)
    demand(len(set(rows))==len(rows)==12590)
    # Use a different construction of the mixed-radix index lists.
    # Check all row input counts and all emitted labels.
    sizes=Counter()
    axes=sum(axis(),())
    tables={}
    for i,s in enumerate(axes):
        for t in range(3):
            lists=[]
            for r in [0,1,2,3,4,5,12]:
                goal=2*int(s[3*r+t])-3
                lists.append([x for x in product([-1,1],repeat=3)if sum(x)==goal])
            table=[]
            for cols in product(*lists[::-1]):
                table.append(tuple(v[0]+6*sum(v[1:]) for v in zip(*cols)))
            tables[i,t]=table
            sizes[i,t]=Counter(table)
    hist=Counter()
    for i,label,*u in rows:
        x,_=profiles[label]
        demand(0<=i<18 and min(u)>=0)
        for t,index in enumerate(u):
            demand(tuple(x[t::3])==tables[i,t][index])
        hist[i]+=1
    for i,line in enumerate((E/'axis6-first.txt').read_text().splitlines()[2:]):
        label,n,kept=nums(line,'rows')
        count=0
        for x,_ in profiles.values():
            a,b,c=[sizes[i,t][tuple(x[t::3])]for t in range(3)]
            count+=a*b*c
        demand((i,count,hist[i])==(label,n,kept))


def replay(cache):
    for prog,filename in [('graph6','graph6-search.txt'),('graph_alt','graph6-alternate.txt')]:
        for i,data in enumerate(blocks(filename)):
            cache.job(f'{prog}-{i}',[cache.compile(prog),i],
                      stdin=E/'graph6-input.txt',out=data.encode())
    inp=cache.folder/'axis-first.in'
    inp.write_bytes((E/'cosines.txt').read_bytes()+(E/'axis6-input.txt').read_bytes())
    path=cache.job('axis-first',[cache.compile('axis_first')],stdin=inp,
                   err=(E/'axis6-first.txt').read_bytes())
    data=path.read_bytes()
    verify_first(data)
    labels=E/'axis6-input.txt'
    joined=cache.folder/'axis-odd.in'
    joined.write_bytes(labels.read_bytes()+data)
    tests=plants()
    for i,(a,b,c) in enumerate(zip(blocks('axis6-odd.txt'),blocks('axis6-probe.txt'),
                                    blocks('axis6-even.txt'))):
        # The first run originally recorded counts only. Require the
        # modular hit from the independent sign computation here as well.
        h,v,r=a.splitlines(keepends=True)
        expected=h+''.join(b.splitlines(keepends=True)[1:-2])+v+r
        cmd=[cache.compile('axis_odd'),i]
        cache.job(f'plant-{i}',[*cmd,'--plant'],stdin=joined,out=tests[i].encode())
        cache.job(f'odd-{i}',cmd,stdin=joined,out=expected.encode())
        cache.job(f'probe-{i}',[*cmd,'--physical'],stdin=joined,out=b.encode())
        cache.job(f'even-{i}',[cache.compile('axis_even'),i],stdin=labels,out=c.encode())


if __name__=='__main__':
    verify()
