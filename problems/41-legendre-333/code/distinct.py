"""Coverage and checkers for two distinct order-three actions.

The compact ledger stores every passing ordered pair at length 111 and
all sign-stage counts. The fast check verifies the completed ranges,
length-111 rows and lift dimensions. The C++ replay is needed to verify
exhaustion of a range and the parallel, independent cyclic lift checks.
"""
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
from lift import demand

E=Path(__file__).resolve().parents[1]/'evidence'
SIZES=(47,339,1917,6150,18144,38110,83328,130899,214223,284620,368912,400496,230610)
TOTALS=((-5,3,3),(13,-15,3),(-5,-3,9),(-5,-9,15))
FILE=E/'distinct.json'
DIGEST='6a7a02877ccb1fba7d9d62a8d51c520353fc50e6e303045d3b452ee1a9d71d7a'


def sha(data):
    return sha256(data).hexdigest()


def read():
    data=FILE.read_bytes()
    demand(sha(data)==DIGEST,'distinct ledger')
    return json.loads(data)


def corr(w):
    # Multiply polynomials with nonnegative coefficients in base 2048.
    # The coefficient bound is 111*9=999, even after cyclic folding.
    z=[(v+3)//2 for v in w]
    direct=sum(t<<(11*j) for j,t in enumerate(z))
    doubled=direct+(direct<<(11*111))
    back=sum(t<<(11*j) for j,t in enumerate(reversed(z)))
    a=(doubled*back)>>(11*110)
    off=9*111-12*sum(z)
    return [4*((a>>(11*s))&2047)+off for s in range(111)]


def codes(s):
    demand(len(s)==111 and set(s)<=set('0123'))
    x=[2*int(c)-3 for c in s]
    demand(sum(x)==1 and all(x[i]==x[10*i%111] for i in range(111)))
    demand(x[0]==1 and abs(x[37])==abs(x[74])==3)
    u=[sum(x[j::3]) for j in range(3)]
    h=TOTALS.index((u[0],*sorted(u[1:])))
    n,rem=divmod(sum(abs(t)==3 for t in x)-2,3)
    demand(rem==0 and 0<=n<=17)
    c=corr(x)
    demand(all(c[s]%3==0 for s in range(1,111,3)))
    m=[sum(x[j::37]) for j in [0,*[pow(2,k,37)for k in range(12)]]]
    energy=m[0]**2+3*sum(v*v for v in m[1:])
    demand((energy-37)%24==0 and (n-1-(energy-37)//24)%3==0)
    return h,n,c,m,energy


def words(i,a,b,margin):
    u,n,c,x,X=codes(a)
    v,m,d,y,Y=codes(b)
    demand((u^1)==v and n+m==17 and n<=8)
    demand(all(c[s]+d[s]==668*(s==0)-6 for s in range(111)))
    demand(min(X,Y)==37+24*i and X+Y==650)
    r,t=([int(j) for j in z.split()] for z in margin.split(' | '))
    demand((x,y)==(r,t) or (x,y)==(t,r))
    return u,n


def example(raw):
    lines=raw.splitlines()
    trials=[]
    for line in lines:
        tag,s,g,*v=line.split()
        demand(tag=='tested' and int(g)==len(trials) and len(v)==7)
        trials.append(list(map(int,v)))
    demand(len(trials)==3)
    return s,trials


def verify(data=None,required=tuple(range(13))):
    book=read() if data is None else data
    demand(required and set(required)<=set(range(13)) and len(book['parts'])==13)
    lifts=book['lifts']
    cover=[bytearray(n) for n in SIZES]
    seen=set()
    ids=Counter()
    totals=Counter()
    for (i,j,a,b,source) in book['words']:
        demand(0<=i<13 and 0<=j<SIZES[i] and (i,j,a,b) not in seen)
        u,n=words(i,a,b,source)
        seen.add((i,j,a,b))
        ids[i,j]+=1
        demand(b in lifts and len(lifts[b])==3)
        totals['pairs']+=1
        totals['64' if u<2 else '172']+=1
        for row in lifts[b]:
            var,dim,ok,num,mod,exact,small=row
            demand(var==18+n and var-12<=dim<=var and ok in (0,1))
            demand(num==ok*3**dim and num>=mod>=exact>=small==0)
            totals['trials']+=num
            totals['mod']+=mod
            totals['exact']+=exact
    demand(set(lifts)=={q[3] for q in seen})
    for i,parts in enumerate(book['parts']):
        prev=0
        for l,r,d,n,m,h,f in parts:
            demand(prev<=l<r<=SIZES[i] and len(d)==64 and int(d,16)>0)
            prev=r
            demand(n>=0 and m>=0 and h>=f>=0)
            demand(f==sum(ids[i,j] for j in range(l,r)))
            cover[i][l:r]=b'\1'*(r-l)
            totals['margins']+=r-l
            totals['small']+=n
            totals['large']+=m
            totals['hits']+=h
            totals['found']+=f
    demand(totals['found']==totals['pairs'])
    for i in required:
        demand(all(cover[i]),f'incomplete split {i}')
    if set(required)==set(range(13)):
        demand(totals==dict(margins=1777795,small=4722170636,large=36984593752,
                            hits=6494,found=945,pairs=945,trials=8134885485,
                            mod=15256,exact=0,**{'64':309,'172':636}))
        demand(len(lifts)==944)
        distinct=tuple(sum(v[k]for rows in lifts.values()for v in rows)for k in (3,4,5))
        demand(distinct==(8130102516,15254,0))
    demand(totals['exact']==0,'surviving exact lift')
    print('different actions:',dict(totals),'distinct larger rows',len(lifts))
    return totals


def normalized(raw,l):
    lines=raw.splitlines()
    results=[]
    for line in lines[:-1]:
        tag,i,a,b=line.split()
        demand(tag=='pair')
        results.append((l+int(i),a,b))
    t,*n=lines[-1].split()
    demand(t=='done' and len(n)==5)
    return list(map(int,n)),sorted(results)


def check_controls(cache,row):
    # Three true sign rows planted against their own integer targets.
    # This is a control of the independent checker, not a Legendre pair.
    x=cache.compile('check_distinct')
    path=cache.folder/'distinct-control.in'
    path.write_text(row+'\n')
    out=cache.job('distinct-control',[x,'--plant'],stdin=path)
    lines=out.read_text().splitlines()
    demand(len(lines)==3)
    for g,line in enumerate(lines):
        p=line.split()
        demand(p[:2]==[row,str(g)] and int(p[-1])>0)


def recheck(cache,lifts):
    if not lifts:
        return
    check_controls(cache,sorted(lifts)[0])
    for j in range(0,len(lifts),32):
        rows=sorted(lifts)[j:j+32]
        f=cache.folder/f'distinct-lifts-{j}.in'
        f.write_text(''.join(s+'\n' for s in rows))
        main=[]
        cyclic=[]
        for s in rows:
            for g,v in enumerate(lifts[s]):
                main.append(' '.join(map(str,('tested',s,g,*v)))+'\n')
                cyclic.append(' '.join(map(str,(s,g,*v[:-1])))+'\n')
        cache.job(f'distinct-lifts-{j}',[cache.compile('distinct_lift')],stdin=f,
                  out=''.join(main).encode())
        cache.job(f'distinct-cyclic-{j}',[cache.compile('check_distinct')],stdin=f,
                  out=''.join(cyclic).encode())


def projection(cache,i,parts,path,words,workers=1):
    a=Path(path).read_bytes().splitlines(True)
    demand(len(a)==SIZES[i])
    pairs=defaultdict(list)
    for k,j,x,y,w in words:
        if k==i:
            demand(a[j].decode().strip()==w)
            pairs[j].append((j,x,y))
    exe=cache.compile('distinct')
    def run(part):
        l,r,d,n,m,h,f=part
        data=b''.join(a[l:r])
        demand(sha(data)==d,'length-37 input mismatch')
        trial=f'distinct-{i}-{l}-{r}'
        src=cache.folder/(trial+'.in')
        src.write_bytes(data)
        got=cache.job(trial,[exe],stdin=src)
        expect=sorted(k for j in range(l,r) for k in pairs.get(j,()))
        demand(normalized(got.read_text(),l)==([r-l,n,m,h,f],expect),trial)
    if workers==1:
        for part in parts:run(part)
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            list(pool.map(run,parts))


def replay(cache,paths,workers=1):
    data=read()
    demand(len(paths)==13 and workers>=1)
    for i,path in enumerate(paths):
        projection(cache,i,data['parts'][i],path,data['words'],workers)
    recheck(cache,data['lifts'])
