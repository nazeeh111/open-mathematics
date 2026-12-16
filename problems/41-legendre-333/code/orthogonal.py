"""Reflection in the 9-coordinate of one word, common order three.

Check normalized 9-profiles, the projected pairs, ranks and volumes.
The C++ programs regenerate the long lists and search the remaining phases.
"""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import json
from lift import demand
from distinct import corr as exact111
from symmetric_check import brackets

E=Path(__file__).resolve().parents[1]/'evidence'
STAGES=(('first',1,0,250000),('plus',1,250000,8188303),('minus',-2,0,8287106))
FILE=E/'orthogonal.json'
DIGEST='08f8e1b84826297211e86dcdb8890e4de5811ba3737629ccd29b4b3592825cd9'
JOIN=('orthogonal16.txt','orthogonal64.txt')

TOT=(((3,-1,-1),(-11,-5,17)),((-5,3,3),(13,-15,3)))
def sum3(x):return tuple(sum(x[j::3])for j in range(3))
def energy(x):return sum(u*u for u in x)
def corr(x):return tuple(sum(a*b for a,b in zip(x,x[k:]+x[:k]))for k in range(len(x)))
def pair(x,y):return all(a+b==668*(j==0)-666//len(x)for j,(a,b)in enumerate(zip(corr(x),corr(y))))
def sign(v):
    demand(v%6 in (1,5))
    return 1 if v%6==1 else -1
def rot(v,d):return tuple(v[(i+d)%12]for i in range(12))+(v[12],)
def tr(s):return tuple(((int(s)>>(3*i))&7)-3 for i in range(13))
def flat(r):
    k=[12]*37
    for i in range(36):k[pow(2,i,37)]=i%12
    return tuple(r[j%3][k[j%37]] for j in range(111))
@cache
def widths(t):
    vals=[i for i in range(-21,22,2)if i%3]
    return [p for p in product(vals,repeat=3)if sum(p)==t]
def short_words(g):
    t=(((3,-1,-1),(-11,-5,17)),((-5,3,3),(13,-15,3)),
       ((11,-5,-5),(-13,5,9)),((-13,7,7),(-7,-3,11)))
    for q,(s,b) in enumerate(t):
        if g and q!=1:continue
        targets=defaultdict(list)
        for a,k,l in widths(s[0]):
           if k!=l:continue
           for u,v,w in ([(1,1,1)]if g else widths(s[1])):
              X=(a,u,w,k,v,v,k,w,u)
              if min((u,v,w),(v,w,u),(w,u,v))!=(u,v,w)or energy(X)>585:continue
              targets[tuple(668*(i==0)-74-c for i,c in enumerate(corr(X)))].append(X)
        allowed={k[0]for k in targets}
        # Bucket the last ordered triple by energy.
        last=defaultdict(list)
        for y2 in ([3*(b[2]//3,)]if g else widths(b[2])):
            last[energy(y2)].append(y2)
        for y0 in widths(b[0]):
           if y0[0]!=min(y0):continue
           for y1 in ([3*(b[1]//3,)]if g else widths(b[1])):
              rem=energy(y0)+energy(y1)
              for e in allowed:
                for y2 in last.get(e-rem,()):
                   Y=tuple(j for z in zip(y0,y1,y2)for j in z)
                   if min(Y,Y[3:]+Y[:3],Y[6:]+Y[:6])!=Y:continue
                   for X in targets.get(corr(Y),()):
                       yield q,X,Y
@cache
def lengths():
   out=defaultdict(list)
   for t in range(2):
      for q,X,Y in short_words(t):
         demand(q<2 and pair(X,Y))
         cx=sum3(list(map(sign,X)))
         cy=sum3(list(map(sign,Y)))
         if t:
            for g,f,h,k in product((1,2),(-3,3),(-3,3),(-3,3)):
                out[q,g,(cx[0],f,f),(cy[0],h,k)].append((X,Y))
         else:out[q,0,cx,cy].append((X,Y))
   for l in out.values():l.sort()
   return out


def margins(mode,log,report=True):
    # Reconstruct the three entries above each site, test all lags on
    # the ordinary 111-cycle and enumerate only actually possible 9-profiles.
    lines=(E/JOIN[mode]).read_text().splitlines()
    last=lines.pop().split()
    demand(last[:2]==['done',str(mode)] and len(lines)==int(last[-1]))
    demand(list(map(int,last[2:]))==log)
    proj=set()
    raw=set()
    result=set()
    for line in lines:
        tag,pick,flip,u,v,h,X0,D,P,R,*data=line.split()
        demand(tag=='pair' and 0<=int(pick)<1777795 and int(flip) in (0,1))
        demand(0<=int(u)<12 and 0<=int(v)<12 and (int(u)-int(v))%6==0)
        h=int(h)
        demand(h in ((1,2) if mode else (0,)))
        d,p,r=map(tr,(D,P,R))
        x,y=(tuple(map(int,z)) for z in (data[:13],data[13:]))
        demand(len(x)==len(y)==13)
        q=tuple((a-2*b)//3 for a,b in zip(x,d))
        A=(tuple(2*a+b for a,b in zip(d,q)),q,q)
        Z=tuple((a-2*b-2*c)//3 for a,b,c in zip(y,p,r))
        L=tuple(a+2*b for a,b in zip(Z,r))
        M=tuple(a+2*b for a,b in zip(Z,p))
        B=(Z,L,M) if mode else (L,M,Z)
        for mat,w in ((A,x),(B,y)):
            demand(all(j in (-3,-1,1,3) for row in mat for j in row))
            demand(tuple(map(sum,zip(*mat)))==w)
        a,b=flat(A),flat(B)
        demand((sum3(a),sum3(b))==TOT[mode])
        demand(all(t+w==668*(j==0)-6 for j,(t,w) in enumerate(zip(exact111(a),exact111(b)))))
        demand(sum(1 if x[k]%4==1 else -1 for k in range(13)for _ in
                   range(1 if k==12 else 3))==int(X0))
        raw.add((A,B))
    for A,B in raw:
        rev=tuple(rot(k,6) for k in A)
        demand((rev,B) in raw,'missing reversal of a projected pair')
        if rev<A:continue
        proj.add((A,B))
        X0=sum((1 if sum(col)%4==1 else -1)*(1 if j==12 else 3)
               for j,col in enumerate(zip(*A)))
        for g in range(3):
            for X,Y in lengths().get((mode,g,tuple(v[12] for v in A),tuple(v[12] for v in B)),[]):
                if X[0]==X0:result.add((A,B,g,X,Y))
    if report:print('projected',mode,len(proj),'templates',len(result))
    return len(proj), sorted(result)


def inputs(rows):
    def line(a,b,g,x,y):
        return ' '.join(map(str,(*a[0],*a[1],*b[0],*b[1],*b[2],g,*x,*y)))
    return ''.join(line(*v)+'\n' for v in rows).encode()


@cache
def orbit_count(total,energy_cap):
    # Independent count before the power screen, using Burnside.
    count=0
    for k in range(12):
        n=gcd(k,12)
        step=12//n
        states={(0,0):1}
        for _ in range(n):
            d=Counter()
            for (s,e),m in states.items():
                for a in range(-3,4):
                    if e+step*a*a<=energy_cap:
                        d[s+step*a,e+step*a*a]+=m
            states=d
        count+=sum(m for (s,e),m in states.items() if s==total)
    demand(count%12==0)
    return count//12


def rank(columns):
    base={}
    for w in columns:
        for i in range(12):
            if not w[i]:continue
            if i not in base:
                base[i]=[(a*w[i])%3 for a in w]
                break
            w=[(x-w[i]*y)%3 for x,y in zip(w,base[i])]
    return len(base)


@cache
def plans(B,twisted):
    # Cyclic lags at 111, one column per free phase orbit. A phase
    # contributes R_i (R_(i-s) - R_(i+s)) to the first moment.
    b=flat(B)
    reps=[pow(2,i,37) for i in range(12)]
    lag=lambda r,d:(37*r+75*d)%111
    shifts=[lag(0,d) for d in reps[:6]]+[lag(1,d) for d in reps[:6]]+[lag(1,-d)for d in reps[:6]]
    columns=[]
    first=True
    counts=[0]*3
    for j,d in enumerate(reps):
        for t in range(3):
            if abs(B[t][j])!=1:continue
            if twisted and t and first:
                first=False
                continue
            indices=[lag(t,k*d) for k in (1,10,26)]
            v=[sum(b[i]*(b[(i-s)%111]-b[(i+s)%111])for i in indices) for s in shifts]
            w=[x%3 for x in v[:6]]+[(x-y)%3 for x,y in zip(v[6:12],v[12:])]
            columns.append((t,w))
            counts[t]+=1
    demand(not twisted or not first)
    return [(len(columns),rank(w for j,w in columns if j!=s),counts[s])for s in range(1 if twisted else 3)]


@cache
def completions(B,Y):
    # Signed row sums over a whole block counted by direct convolution.
    wanted=tuple(x-sign(x) for x in Y)
    demand(sum(sign(x)for x in Y)==B[-1])
    states={(0,0,0):1}
    for v in B[:12]:
        d=Counter()
        for s,k in states.items():
            if abs(v)==3:
                d[tuple(a+v for a in s)]+=k
            else:
                for j in range(3):
                    d[tuple(a+(-3 if i==j else 3)*v for i,a in enumerate(s))]+=k
        states=d
    return states[wanted]


def sign_records(rows,raw,mode,report=True):
    counts=defaultdict(Counter)
    demand(len(rows)==len(raw))
    for j,((A,B,g,X,Y),line) in enumerate(zip(rows,raw)):
        ident,graph,block,n,r,dim,m,ok,visits,q,y,h,h1=line
        demand((ident,graph)==(j,g))
        options=[]
        for t,(u,rank0,size) in enumerate(plans(B,bool(g))):
            v=completions(B[t],Y[t::3])
            free=u-rank0-size
            options.append((v*3**free,t,u,rank0,free,v))
        demand(min(options)==(m*3**dim,block,n,r,dim,m),'phase volume')
        demand(m>=ok>=0 and (r!=12 or m==ok) and visits==ok*3**dim)
        demand(visits>=q>=y>=h>=h1==0,'unresolved symmetry survivor')
        for label,a in zip(('cases','blocks','consistent','visits','quadratics','nine','even','exact'),
                           (1,m,ok,visits,q,y,h,h1)):
            counts[g][label]+=a
    if report:
        for k in sorted(counts):print('second word',mode,k,dict(counts[k]))
    return counts


def sha(blob):
    return sha256(blob).hexdigest()


def record():
    raw=FILE.read_bytes()
    demand(sha(raw)==DIGEST,'reflection ledger')
    return json.loads(raw)


def verify(data=None):
    book=record() if data is None else data
    demand(sum(1 for _ in short_words(0))==8 and sum(1 for _ in short_words(1))==2)
    demand(pow(10007,36,37)==1 and all(pow(10007,k,37)!=1 for k in (12,18)))
    demand(all(10007%i for i in range(2,isqrt(10007)+1)))
    _,c=brackets(E/'cosines.txt')
    for j in range(1,37):
        a=abs(c[9*j])
        s=isqrt(10**12-a*a)
        demand(s>13 and (s-13)**2+(a+1)**2<=10**12<=(s+13)**2+(a-1)**2)
    demand(3*(14925000-1554)**2>668*10**12 and (12925000-1554)**2>167*10**12)
    for stage,b,l,r in STAGES:
        v=book['v'][stage][1]
        demand(v[:4]==[b,orbit_count((-14-b)//3,(222-b*b)//3),r if stage!='first' else 8188303,r-l])
        demand(len(v)==19)
    for i,(b,s) in enumerate(((2,2),(2,-4),(-1,-4))):
        v=book['d'][i][1]
        demand(v[:2]==[i,orbit_count((s-b)//3,(167-b*b)//3)])
    for mode,item in enumerate(book['jobs']):
        n,rows=margins(mode,item['join'])
        demand(n==item['projections'] and sha(inputs(rows))==item['input'])
        counts=sign_records(rows,item['sign'],mode)
        demand(set(counts)==({0} if mode==0 else {0,1,2}))
        totals=sum(counts.values(),Counter())
        names=('cases','visits','quadratics','nine','even','exact')
        demand(tuple(totals[k]for k in names)==(
            (1073,3190203224,4377965,16033,1,0),
            (4969,6052588803,8303115,5434674,304,0))[mode])
        stream=''.join('tested '+' '.join(map(str,v))+'\n'for v in item['sign']).encode()
        demand(sha(stream)==('3a16b0dd30be9d174d2254e3993cfcefcfe5e3feaf9795bbfa8efa9629e02428',
                             'c10ecc352f3224fda512632c3c18a9fd705de1df4d0f4c13745f6a0abe9a9b8e')[mode])
    demand(len(book['jobs'])==2)


def command_input(w):
    return ' '.join(w)+'\n'


def cyclic_line(item,line):
    B=item[1]
    s=''.join(str((x+3)//2) for x in flat(B))
    return command_input([str(line[0]),str(line[1]),str(line[2]),s,*map(str,item[4])])


def replay_stages(cache,paths,book):
    demand(len(paths)==13)
    base=(E/'cosines.txt').read_bytes().rstrip()+b'\n'
    entries=[]
    for tag,b,l,r in STAGES:
        p=cache.job('orth-v-'+tag,[cache.compile('ortho_v'),b,l,r],stdin=E/'cosines.txt')
        raw=p.read_bytes()
        demand(sha(raw)==book['v'][tag][0],'mixed stage '+tag)
        lines=raw.decode().splitlines()
        demand(list(map(int,lines.pop().split()[1:]))==book['v'][tag][1])
        entries+=lines
    matches=[[],[]]
    for h in range(3):
        select=sorted({int(s.split()[-1]) for s in entries if (s[2]=='0')==(h==0)})
        src=cache.folder/f'orth-d-{h}.in'
        src.write_bytes(base+''.join(str(k)+'\n' for k in select).encode())
        p=cache.job(f'orth-d-{h}',[cache.compile('ortho_d'),h],stdin=src)
        raw=p.read_bytes()
        demand(sha(raw)==book['d'][h][0],'first side')
        lines=raw.decode().splitlines()
        demand(list(map(int,lines.pop().split()[1:]))==book['d'][h][1])
        matches[int(h>0)]+=lines
    for mode in range(2):
        vs=[s for s in entries if (s[2]=='0')==(mode==0)]
        src=cache.folder/f'orth-j-{mode}.in'
        with src.open('wb') as f:
            f.write(base)
            for part in (vs,matches[mode]):
                f.write((str(len(part))+'\n').encode())
                f.writelines((v[2:]+'\n').encode() for v in part)
            for name in paths:
                f.write(Path(name).read_bytes())
        cache.job(f'orth-j-{mode}',[cache.compile('ortho_j'),mode],stdin=src,
                  out=(E/JOIN[mode]).read_bytes())


def replay_signs(cache,rows,raw,mode):
    demand(len(rows)==len(raw))
    for lo in range(0,len(rows),100):
        hi=min(lo+100,len(rows))
        f=cache.folder/f'orth-sign-{mode}-{lo}.in'
        f.write_bytes(inputs(rows[lo:hi]))
        g=cache.folder/f'orth-cyclic-{mode}-{lo}.in'
        alt=[]
        expect=[]
        for i in range(lo,hi):
            v=[i-lo,*raw[i][1:]]
            alt.append(cyclic_line(rows[i],v))
            expect.append('tested '+' '.join(map(str,v))+'\n')
        g.write_text(''.join(alt))
        for tag,program,source in (('sign','ortho_b',f),('cyclic','check_ortho',g)):
            cache.job(f'orth-{tag}-{mode}-{lo}',[cache.compile(program)],stdin=source,
                      out=''.join(expect).encode())


def plant(g):
    # Artificial sign row with graph symmetry and reflection on j.
    # Only the second word is tested. This is not a Legendre pair.
    # j and -j receive the same phase. Use 2^k, 0<=k<6,
    # as representatives for the action of -1 and 10.
    use={}
    for k in range(6):
        for h in range(3):
            for sign0 in (1,-1):use[sign0*pow(2,k,37)*pow(10,h,37)%37]=(k,h)
    demand(len(use)==36)
    w=[]
    for i in range(333):
        r,j=i%9,i%37
        t,k=r%3,r//3
        if j:
            orbit,h=use[j]
            a=(1,-1,3,-3,3,-3)[orbit]
            b=(orbit+g*h*t)%3
        else:
            a=(1,-3,3)[t]
            b=0
        w.append(a//3 if abs(a)==3 else -a if b==k else a)
    demand(sum(w)==1 and all(w[i]==w[i*73%333]==w[i*(10+111*g)%333]for i in range(333)))
    B=tuple(tuple(sum(w[(37*t+297*j)%111::111]) for j in [*[pow(2,k,37) for k in range(12)],0])
            for t in range(3))
    demand(flat(B)==tuple(sum(w[i::111])for i in range(111)))
    Y=tuple(sum(w[i::9]) for i in range(9))
    return (B,B,g,Y,Y),w


def controls(cache):
    for g in range(3):
        sample,w=plant(g)
        main=cache.folder/f'orth-control-{g}.in'
        main.write_bytes(inputs([sample]))
        src=cache.job(f'orth-control-{g}',[cache.compile('ortho_b')],stdin=main)
        *found,summary=src.read_text().splitlines()
        demand(found and len(found)==int(summary.split()[-1]))
        demand('retained 0 '+''.join('+' if k==1 else '-' for k in w) in found)
        for line in found:
            signs=[1 if c=='+' else -1 for c in line.split()[2]]
            demand(len(signs)==333 and tuple(sum(signs[i::9])for i in range(9))==sample[-1])
            c=corr(tuple(signs))
            demand(all(c[i]==c[i*73%333]for i in range(333)))
        other=cache.folder/f'orth-alt-control-{g}.in'
        other.write_text(cyclic_line(sample,list(map(int,summary.split()[1:]))))
        cache.job(f'orth-alt-control-{g}',[cache.compile('check_ortho')],stdin=other,
                  out=(summary+'\n').encode())


def replay(cache,paths):
    controls(cache)
    book=record()
    replay_stages(cache,paths,book)
    for i,v in enumerate(book['jobs']):
        n,rows=margins(i,v['join'],False)
        demand(n==v['projections'] and sha(inputs(rows))==v['input'])
        replay_signs(cache,rows,v['sign'],i)


if __name__=='__main__':verify()
