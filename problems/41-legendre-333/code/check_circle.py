"""Independent scalar reconstruction of the last circle case.

Form both systems by perturbing a literal word and taking lag differences.
Use ordinary elimination and direct integer correlations on completions.
"""
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")

E=Path(__file__).resolve().parents[1]/'evidence'
R=tuple(pow(2,i,37) for i in range(12))
INDEX={pow(2,i,37):i%12 for i in range(36)}
N=[0]*12


def solve(columns,target):
    a=[list(v)for v in zip(*columns,target)]
    piv=[]
    for j in range(12):
        l=len(piv)
        h=next((k for k in range(l,len(a))if a[k][j]%3),None)
        if h is None:
            continue
        a[l],a[h]=a[h],a[l]
        a[l]=[u*a[l][j]%3 for u in a[l]]
        for i,row in enumerate(a):
            if i!=l:
                a[i]=[(v-w*row[j])%3 for v,w in zip(row,a[l])]
        piv.append(j)
    for row in a[len(piv):]:
        if row[-1]%3:
            return
    free=[i for i in range(12)if i not in piv]
    for t in product(range(3),repeat=len(free)):
        x=[0]*12
        for j,w in zip(free,t):
            x[j]=w
        for row,j in zip(a,piv):
            x[j]=(row[-1]-sum(row[k]*x[k] for k in free))%3
        yield x


def assemble(columns):
    return [(1,-3,-3)[i%3] if i%37==0 else columns[INDEX[i%37]][i%3] for i in range(111)]


def lag(x,d):
    return sum(u*v for u,v in zip(x,x[d:]+x[:d]))


def test(a,y):
    m=[y[j]for j in R]
    assert y[0]==-5
    # Take only (1,d) and (1,-d), d=2^k for k=0,...,5.
    ids=[next(i for i in range(111) if i%3==1 and i%37==j)for j in R]
    first=[lag(a,i)for i in ids]
    def residual(v,q):
        w=assemble([(h+j,j-i,j+i)for h,i,j in zip(m,v,q)])
        f=[(u+lag(w,i))%3 for i,u in zip(ids,first)]
        return ([x-y for x,y in zip(f,f[6:])],
                [x+y for x,y in zip(f,f[6:])]+[sum(m)+sum(q)-4])
    x0,y0=residual(N,N)
    vc=[];qc=[]
    for j in range(12):
        t=[int(i==j) for i in range(12)]
        vc.append([u-v for u,v in zip(residual(t,N)[0],x0)])
        qc.append([u-v for u,v in zip(residual(N,t)[1],y0)])
    opts={}
    for row in product((-3,-1,1,3),repeat=3):
        i,j,k=row
        opts.setdefault((sum(row),(j-k)%3,(i-sum(row))%3),[]).append(row)
    c=[0]*6
    for v in solve(vc,[-x for x in x0]):
        c[0]+=1
        left,right=residual(v,N)
        assert all(x%3==0 for x in left)
        for q in solve(qc,[-x for x in right]):
            c[1]+=1
            lists=[opts.get(key,())for key in zip(m,v,q)]
            if not all(lists):continue
            c[2]+=1
            if sum(abs(i)==3 for l in lists for i in l[0])!=7:continue
            c[3]+=1
            for t in product(*lists):
                if sum(l[0]for l in t)!=4 or sum(l[1]for l in t) not in (-4,2):continue
                b=assemble(t)
                assert sum(b)==1 and all(sum(b[i::37])==y[i] for i in range(37))
                assert sum(i*i for i in a+b)==662
                c[4]+=1
                if all(lag(a,j)+lag(b,j)==-6 for j in range(1,56)):
                    c[5]+=1
    return c


def verify():
    book=json.loads((E/'circle.json').read_text())
    case=next(v for v in book['cases']if 'factor'in v)
    x=[1 if t=='+' else -1 for t in case['row']]
    a=[sum(x[i::111])for i in range(111)]
    for y in case['margins']:
        c=test(a,y)
        print('scalar circle',c,flush=True)
        assert c==[729,177147,98565,5082,1039,0]


if __name__=='__main__':
    verify()
