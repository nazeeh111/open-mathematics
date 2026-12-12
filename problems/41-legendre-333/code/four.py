"""Certify the one-sided order-four classification at length 37.

An independent enumeration uses triples and a determinant in the period
basis. The ideal certificates need no lattice reduction here.
"""
from collections import Counter, defaultdict
from itertools import product
from math import gcd, prod
from pathlib import Path
import json
import sys

from separation import primality

ROOT=Path(__file__).resolve().parents[1]
EVIDENCE=ROOT/'evidence'
ORBITS=[tuple(pow(2,i+9*j,37) for j in range(4)) for i in range(9)]
H=ORBITS[0]
ANG=[v[0] for v in ORBITS]
ABC=tuple(range(-9,10,2))


def check(x,where):
    if not x:
        raise ValueError(where)


def expand(x):
    out=[x[0]]*37
    for i,coset in enumerate(ORBITS):
        for j in coset:
            out[j]=x[1+i]
    return out


def key(x):
    return ''.join(str((v+9)//2) for v in x)


def entries(k):
    return [2*int(d)-9 for d in k]


def corr(x):
    return [sum(a*b for a,b in zip(x,x[j:]+x[:j])) for j in range(len(x))]


def target(x):
    t=[-z for z in corr([(1-a)//2 for a in expand(x)])]
    t[0]+=167
    return t


def determinant(a):
    prev=1
    sign=1
    for k in range(len(a)-1):
        if not a[k][k]:
            i=next((i for i in range(k+1,len(a)) if a[i][k]),None)
            if i is None:return 0
            a[i],a[k]=a[k],a[i]
            sign=-sign
        pivot=a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j]=(a[i][j]*pivot-a[i][k]*a[k][j])//prev
        prev=pivot
    return sign*a[-1][-1]


def norm(t):
    # Basis eta_i=sum(z^a for a in 2^i H4). Subtract the constant
    # coefficient from all nine other coefficients because sum eta_i=-1.
    shifts=[[t[(i-a)%37]-t[-a] for a in range(1,37)] for i in ANG]
    return determinant([[sum(row[j-1] for j in c) for c in ORBITS] for row in shifts])


def candidates():
    # Split the nine noncentral entries into three independently listed
    # triples. The first entry must be minimal. The other eight may tie it.
    from cosines import table
    cos=table()
    periods=[sum(cos[9*i] for i in v) for v in ORBITS]
    threshold=25846028
    found={}
    count=0
    for a in ABC:
        pieces=[]
        for j in range(3):
            pool=ABC[(a+9)//2:]
            box=defaultdict(list)
            for tri in product((a,) if not j else pool,pool,pool):
                cost=sum(t*t for t in tri)
                if cost>147:
                    continue
                spec=tuple(sum(tri[i]*periods[(3*j+i+r)%9] for i in range(3)) for r in range(9))
                box[sum(tri)].append((cost,tri,spec))
            pieces.append({s:sorted(v) for s,v in box.items()})
        for c in (-3,5):
            total=(1-c)//4
            limit=(613-c*c)//4
            for s,left in pieces[0].items():
                for t,mid in pieces[1].items():
                    tail=pieces[2].get(total-s-t)
                    if not tail:continue
                    for p,x,f in left:
                        for q,y,g in mid:
                            if p+q+tail[0][0]>limit:break
                            v=c*1000000+f[0]+g[0]
                            for r,z,h in tail:
                                if p+q+r>limit:break
                                if abs(v+h[0])>threshold:continue
                                if any(abs(c*1000000+f[i]+g[i]+h[i])>threshold for i in range(1,9)):
                                    continue
                                w=x+y+z
                                if min(w[i:]+w[:i] for i in range(9))!=w:continue
                                u=(c,)+w
                                count+=1
                                Q=norm(target(u))
                                if Q>0:
                                    found[key(u)]=Q
    return count,found


def rem(a,b,p):
    out=a[:]
    inv=pow(b[-1],-1,p)
    while out and out[-1]%p==0:out.pop()
    while len(out)>=len(b):
        weight=out[-1]*inv%p
        for j,v in enumerate(reversed(b),1):
            out[-j]=(out[-j]-weight*v)%p
        while out and not out[-1]:out.pop()
    return out


def common(t,p):
    a,b=[1]*37,t[:]
    while b and b[-1]%p==0:b.pop()
    while b:a,b=b,rem(a,b,p)
    return [v*pow(a[-1],-1,p)%p for v in a]


def conv(a,b):
    return [sum(a[i]*b[(j-i)%37] for i in range(37)) for j in range(37)]


def check_bad(b,t,q):
    # Recover g from C_b = t*g and confirm that identity in Z[C37].
    # On the augmentation ideal, the eight other factors invert t up to q.
    c=corr(b)
    g=c
    for a in ANG[1:]:
        g=conv(g,[t[a*i%37] for i in range(37)])
    g=[i//q for i in g]
    check(sum(g)==0 and conv(t,g)==c,"quotient autocorrelation")
    check(g[0]==4 and sum(map(abs,g))>g[0]**2,"short-vector inequality")
    return sum(map(abs,g))


def roots(t,p):
    # Two pairs of inverse roots. Order or generator choices are immaterial.
    for base in range(2,p):
        z=pow(base,(p-1)//37,p)
        if z!=1:break
    check(z!=1 and pow(z,37,p)==1,"primitive root")
    out=[]
    for j in range(1,19):
        row=[pow(z,j*i,p) for i in range(37)]
        if sum(u*v for u,v in zip(t,row))%p==0:
            out.append((p,row,[row[-i] for i in range(37)]))
    check(len(out)==2,"split prime count")
    return out


def group(x):
    c=sum(i*r for i,r in enumerate(x))%37
    return {k for k in range(1,37) if all(x[(c+k*i)%37]==x[(c+i)%37] for i in range(37))}


def check_family(x,t,q,factors,vectors):
    odd=[]
    fixed=[]
    for p,e in factors:
        if p%37==1:
            check(e==1,"split exponent")
            odd+=roots(t,p)
        else:
            d=common(t,p)
            check(p%37==6 and e==2 and len(d)==5,"unique inert quartic")
            fixed.append((p,d))
    check(len(fixed)==1 and len(odd) in (2,4,6),"factor types")
    masks=set(product((0,1),repeat=len(odd)))
    answers=[]
    costs=[]
    for b in vectors:
        check(len(b)==37 and all(type(u) is int for u in b),"vector")
        if sum(b)==1:
            y=b
            check(set(y)<=set(ABC) and group(y)=={1} and group(expand(x))==set(H),"stabilizers")
            check([a+v for a,v in zip(corr(expand(x)),corr(y))]==[650]+[-18]*36,"partner")
            answers.append(y)
            b=[(1-u)//2 for u in y]
        else:
            check(sum(b)==0,"test vector sum")
            costs.append(check_bad(b,t,q))
        # Decimate the certificate, not the original unknown. A valid one
        # may serve all four orientations related by H4.
        for h in H:
            w=[b[j*h%37] for j in range(37)]
            for p,d in fixed:
                check(not rem(w,d,p),"fixed prime")
            mask=[]
            for p,r,s in odd:
                vals=[sum(a*v for a,v in zip(w,row))%p==0 for row in (r,s)]
                check(sum(vals)==1,"one orientation")
                mask.append(int(vals[1]))
            check(tuple(mask) in masks,"duplicate orientation")
            masks.remove(tuple(mask))
    check(not masks,"missed orientation")
    check(len(answers)<=1,"repeated first profile")
    return answers,costs


def process(data,enumerated=None):
    prove=primality(data['lucas'])
    rows=data['screen']
    check(len(rows)==7702,"screen size")
    if enumerated is not None:
        check({k:v[0] for k,v in rows.items()}==enumerated,"profile coverage")
    remaining=Counter()
    answers={}
    costs=[]
    families=set()
    for label,(q,proof) in rows.items():
        x=entries(label)
        check(len(x)==10 and sum(expand(x))==1 and sum(a*a for a in expand(x))<=613,"word")
        t=target(x)
        check(norm(t)==q and q>0,"nonic norm")
        if type(proof)is int:
            p=proof
            prove(p)
            check(p!=37 and q%p==0,"divisor")
            d=next(i for i in range(1,37) if pow(p,i,37)==1)
            f=d//gcd(d,4)
            e=0
            while q%p==0:
                e+=1
                q//=p
            check(d%2==0 and e%f==0 and (e//f)%2==1,"norm parity")
            continue
        remaining['norm']+=1
        check(len({p for p,e in proof})==len(proof) and prod(p**e for p,e in proof)==q,"factorization")
        impossible=False
        for p,e in proof:
            prove(p)
            check(p!=37 and e>0,"unramified factor")
            if pow(p,9,37)!=1 and len(common(t,p))-1>2*e:impossible=True
        if impossible:continue
        families.add(label)
        found,c=check_family(x,t,q,proof,data['vectors'][label])
        if found:answers[label]=found[0]
        costs+=c
        remaining['families']+=1
        remaining['assignments']+=4*(len(found)+len(c))
    check(families==set(data['vectors']),"case list")
    check(remaining==dict(norm=207,families=24,assignments=264),"case counts")
    check(len(answers)==6 and len(costs)==60 and min(costs)==24,"final count")
    return answers


def reflected_partner():
    # If a second sign row has the multiplier (-1,1), its 3-marginal
    # has a repeated value. Use no divisibility condition on that row.
    alphabet=range(-21,22,2)
    first=[i for i in alphabet if (i-36)%8 in (1,7)]
    def signature(x):
        return tuple(corr(x)[:5])
    def columns(s):
        return [v for v in product(first,repeat=3) if sum(v)==s]
    totals=[(3,(-11,-5,17)),(-5,(-15,3,13)),(11,(-13,5,9)),(-13,(-7,-3,11))]
    counts=[]
    for u,classes in totals:
        c=(1-u)//2
        keys=set()
        count=0
        for i,j,k in product(alphabet,repeat=3):
            a=u-2*k
            b=c-i-j
            if abs(a)>21 or abs(b)>21:continue
            v=signature((a,i,j,k,b,b,k,j,i))
            if v[0]>585:continue
            count+=1
            keys.add((594-v[0],)+tuple(-74-q for q in v[1:]))
        n=0
        for cols in product(*map(columns,classes)):
            w=signature(sum(zip(*cols),()))
            if w[0]>585:continue
            n+=1
            check(w not in keys,"reflected partner")
        counts.append((n,count))
    check(counts==[(3051,885),(3177,844),(4032,762),(5373,699)],"length-nine counts")
    return counts


def verify():
    data=json.loads((EVIDENCE/'four.json').read_text())
    answers=process(data)
    check(answers==json.loads((EVIDENCE/'four-partners.json').read_text()),"published list")
    reflected_partner()
    print("order four: 7702 norms, 207 factorizations, 24 families, 60 exclusions, 6 partners")


if __name__=='__main__':
    if '--enumerate' in sys.argv:
        count,words=candidates()
        print("rounded",count,"positive norm",len(words))
        for k,q in sorted(words.items()):
            print(*entries(k),q)
    else:
        verify()
