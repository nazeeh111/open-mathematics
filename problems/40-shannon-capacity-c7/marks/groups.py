
"""Secondary marks grouped into independently certified homogeneous lists."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations
from math import prod
from raw import DEN,check,plus
from weights import DIRECTIONS,TYPES,G,add,multiply,constant,scale,sum_terms,fill


def nth(n,k):
    check(n>=0 and k>=1,'root range')
    if n==0:return 0
    x=1<<((n.bit_length()+k-1)//k)
    while True:
        y=((k-1)*x+n//(x**(k-1)))//k
        if y>=x:break
        x=y
    check(x**k<=n<(x+1)**k,'root bracket')
    return x


def conv(terms):
    acc={(0,0):1}
    for p in terms:
        new=Counter()
        for (i,d),v in acc.items():
            for (j,c),w in p.items():
                new[i+j,d+c]+=v*w
        acc=new
    return acc


def panels(aux,frames):
    flip=aux['flip']
    rules=aux['binary']
    @cache
    def build(k,n):
        if n==1:
            edges,terms=frames[k]
            values={}
            for tag,sets in terms.items():
                values[tag]={(j,d):v for j,indices in enumerate(((1,3),(0,2)))
                             for d,v in plus(sets[i] for i in indices).items()}
            return edges,values
        le,left=build(k,n-1)
        re,right=build(k,1)
        al={**left,'*':{(0,0):1}}
        def apart(x,y):
            return (x[0],y[0]) in le or (flip[x[1]],flip[y[1]]) in re
        for terms in rules.values():
            check(all(apart(x,y) for x,y in combinations(terms,2)),'panel internal')
        edges={(p,t) for p in rules for t in rules if
               all(apart(x,y) for x in rules[p] for y in rules[t])}
        masses={key:plus(conv((al[a],right[flip[b]])) for a,b in rows) for key,rows in rules.items()}
        return edges,masses
    @cache
    def pack(k,shape):
        parts=[build(k,n) for n in shape]
        codes=[('ZVAB' if t=='NVAB' else t) for t in aux['rowsets'][str(len(shape))]]
        for row,other in combinations(codes,2):
            check(any((a,b) in edge for a,b,(edge,_) in zip(row,other,parts,strict=True)),
                  'panel pair')
        values=plus(conv(z[1][x] for z,x in zip(parts,t,strict=True)) for t in codes)
        final=defaultdict(dict)
        for (r,d),x in values.items():
            check(0<=r<=sum(shape) and 0<=d<=sum(shape)*k and x>0,'exponents')
            final[r][d]=x
        return sum(shape),dict(final)
    return pack


def normal(k,first,branch):
    """The four panel lengths for a group. 0 is an anchor and 1 a target."""
    if k==1:
        return (3,3,3,4) if branch and first!=1 else (2,3,3,4)
    if k==2:
        return (1,2,2,3) if branch and first==1 else (1,2,2,2)
    if k==3 or k==5 and first in [5,6]:return (1,1,1,2)
    return (1,1,1,1)


def synth(doc,frames,blocks,plain,joint,param,plan=normal,scheme=None,prep=None):
    scheme=scheme or doc['scheme']
    conf=scheme['rows']
    delta=scheme['denominator']
    fee=dict(zip(DIRECTIONS,scheme['prices'],strict=True))
    factor=10**350
    powers=[factor]
    for r in range(60):powers.append((powers[-1]*DEN**5)//param**5)
    def price(p):
        check(all(0<=i<=60 and x>0 for i,x in p.items()),'invalid layer')
        return sum(x*powers[i] for i,x in p.items())//(factor//G)
    H={w:{tuple(zip(w,r,strict=True)):price(z) for r,z in p.items()} for w,p in joint.items()}
    L=[{sig:price(v) for sig,v in row.items()} for row in blocks]
    unmarked=list(map(price,plain))
    raw=Counter()
    for i,j in conf:
        for sig,x in L[i].items():raw[sig]+=x*unmarked[j]
    a={s:v//G for s,v in raw.items()}
    pairs=sorted({(s[0],s[1][0]) for s in a if len(s)==2})
    pack=prep or panels(doc['auxiliary'],frames)
    @cache
    def packet(k,shape):
        m,actual=pack(k,shape)
        return m,{i:price(z) for i,z in actual.items()}
    bundles={}
    for branch in [0,1]:
        for t,k in pairs:
            bundles[branch,t,k]=packet(k,plan(k,t[0],branch))
    def group(branch,t,k,basis):
        m,coefs=bundles[branch,t,k]
        x,y=(basis.get((t,(k,j)),0) for j in [0,1])
        v=[coefs.get(i,0)*x**(m-i)*y**i for i in range(m+1)]
        r=nth(sum(v)//G,m)
        check(r>0,'group root')
        return r,v
    coeff={t:a.get((t,),0) for t in TYPES}
    for t,k in pairs:
        r,w=group(0,t,k,a)
        coeff[t]+=r
    u=a[()]
    check(0<u<G and min(coeff.values())>0,'weights')
    D={t:constant(0) for t in TYPES}
    probs=Counter()
    for n,i,*w in scheme['right']:
        check(n>0 and 0<=i<len(w)<=4,'right instruction')
        probs[w[i]]+=n
        counts=w[:i]+w[i+1:]
        den=delta*prod(fee[k]*G for k in counts)
        for seq,v in H[tuple(w)].items():
            num=n*v*prod(coeff[t]*delta for j,t in enumerate(seq) if j!=i)
            t=seq[i]
            D[t]=add(D[t],scale(num//den,(1,)+tuple(counts.count(k) for k in DIRECTIONS)))
    check(all(probs[k]==delta for k in DIRECTIONS),'total probability')
    right=[]
    for row in L:
        def amount(s,v):
            x=constant(v*G**(2-len(s)))
            for t in s:x=multiply(x,D[t])
            return x
        right.append(sum_terms(amount(s,v) for s,v in row.items()))
    U=defaultdict(lambda:constant(0))
    for i,j in conf:
        for s,x in L[i].items():U[s]=add(U[s],scale(x,right[j]))
    values={s:v[0]//G**3 for s,v in U.items()}
    # Enclose weighted anchor counts to precision 10^-90.
    prec=10**90
    def mass(U,up):
        v=U[0]//G**3
        if not v:return constant(0)
        return (v,)+tuple((x*v*prec+up*(U[0]-1))//U[0] for x in U[1:])
    ranked=[]
    for t,k in pairs:
        r,v=group(1,t,k,values)
        total=sum(v)*(len(v)-1)
        signed=sum(i*n for i,n in enumerate(v))
        ranked.append((t,k,r,total-signed,signed))
    def bound(up):
        E={t:mass(U[t,],up) for t in TYPES}
        for t,k,r,p,q in ranked:
            group=constant(r)
            for j,amount in enumerate((p,q)):
                if not amount:continue
                v=U[t,(k,j)]
                den=(p+q)*v[0]
                part=(0,)+tuple((r*amount*x*prec+up*(den-1))//den for x in v[1:])
                group=add(group,part)
            E[t]=add(E[t],group)
        z=Counter()
        for n,*w in scheme['left']:
            for k in w:z[k]+=n
        z[0]=delta-sum(z.values())
        check(min(z.values())>0 and len(z)==10,'type support')
        terms=[(z[0],mass(U[()],up),G,())]
        for n,*w in scheme['left']:
            v=fill(H[tuple(w)],lambda j,t:E[t])
            terms.append((n,v,G**(len(w)+1),tuple(w)))
        total=[0]*9
        score=0
        for n,v,den,w in terms:
            a,b=(v[0]*delta**len(w),den*prod(z[k] for k in w)) if w else (v[0]*delta,den*z[0])
            score+=10**35*n*(a-b)//(delta*a)
            for k,x in enumerate(v[1:]):total[k]+=(n*x+up*(delta*v[0]-1))//(delta*v[0])
        return score,total
    score,lo=bound(0)
    again,hi=bound(1)
    check(score==again and min(lo)>0 and all(a<=b for a,b in zip(lo,hi)),'counts')
    check(G*sum(hi)<4*prec*(G-u),'C bound')
    reserve=0
    for k,a,b in zip(DIRECTIONS,lo,hi,strict=True):
        z=sum(lo)*G*fee[k]
        reserve+=10**35*(a*z-b*b*delta*(G-u))//(prec*z)
    return score+reserve,score,reserve,lo,hi,dict(u=u,H=H,L=L,anchor=coeff,bundles=bundles,pairs=pairs)
