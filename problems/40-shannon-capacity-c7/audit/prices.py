"""Second check of the 9841-row bound by signed polynomial prices.

Use the menu definition from catalogue.py. Compute the inverse of the
binding incidence matrix over Q, clear one common denominator, and check
the resulting polynomial identity coefficient by coefficient. Test signs
by integer substitution at the two endpoints without interval elimination.
"""
from fractions import Fraction as F
from collections import Counter
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from catalogue import menus, DATA, Grammar, read
if not __debug__:raise RuntimeError('assertions required')


def sub(v,w,a):
    if not a:return
    for t,x in w.items():
        v[t]=v.get(t,0)-a*x
        if not v[t]:del v[t]
def solve(equations,d):
    # Solve an integer incidence system symbolically. Record every
    # solution as a rational linear combination of prices.
    import heapq
    n=len(equations)
    q={i:[{j:1 for j in row},{i:1}] for i,row in equations.items()}
    uses=[set() for _ in range(d)]
    heap=[]
    for i,(a,w) in q.items():
        heapq.heappush(heap,(len(a),i))
        for j in a:uses[j].add(i)
    history=[];cost=0
    for step in range(min(n,d)):
        while heap:
            size,i=heapq.heappop(heap)
            if i in q and len(q[i][0])==size and size:break
        else:break
        a,w=q.pop(i)
        j=min(a,key=lambda c:(len(uses[c]),abs(a[c]),c))
        for k in a:uses[k].remove(i)
        m=a.pop(j)
        if m!=1:
            z=-1 if m==-1 else F(1,m)
            for v in [a,w]:
                for k in v:v[k]*=z
        for u in sorted(uses[j]):
            b,y=q[u];h=b.pop(j)
            before=b.keys()&a.keys()
            sub(b,a,h);sub(y,w,h)
            after=b.keys()&a.keys()
            for k in after-before:uses[k].add(u)
            for k in before-after:uses[k].remove(u)
            heapq.heappush(heap,(len(b),u))
            cost+=len(a)+len(w)
        history.append((j,a,w))
    assert len(history)==n==d and not q
    print('rank',len(history),d,'constraints',n,'remaining',len(q),'cost',cost,flush=True)
    result=[{} for _ in range(d)]
    for j,A,w in reversed(history):
        for k,x in A.items():sub(w,result[k],x)
        result[j]=w
    return result


def absolute_test(w,cover,rate,claimed):
    num=int(str(rate).replace('.',''));den=10**36
    assert len(str(num))==37
    used=[Counter() for v in w];sumpr=Counter()
    terms=Counter()
    pre={k:[v**k*den**(350-k) for v in (num,num+1)] for k in range(0,350,5)}
    def ok(q):
        if not q:return True
        return sum(int(x)*pre[k][int(x<0)] for k,x in q.items() if x)>=0
    unit=lcm(*(z[2] for z in cover))
    for cl,raw,div in cover:
        f=Counter()
        for i,m in raw:
            sub(f,w[i],-m*(unit//div))
        if not ok(f):terms['negative']+=1
        sumpr.update(f)
        for i in cl:used[i].update(f)
    for i,q in enumerate(used):
        sub(q,w[i],unit)
        if any(q.values()):
            terms['slack']+=1
            if not ok(q):terms['failed']+=1
    sub(sumpr,claimed,unit)
    print('sum delta',len(sumpr),max(map(abs,sumpr.values()),default=0),'common denominator',unit,'stats',terms,flush=True)
    return not any(sumpr.values()) and not (terms['negative'] or terms['failed'])


def main():
    doc=read(DATA/'code.json.gz')
    g=Grammar(read(DATA/'verified.json')['side_counts'],doc['switches'],
              doc['variants'],doc['links'],doc['copies'])
    selection=read(DATA/'interior.json')
    masks,weights,chosen=menus(g,read(DATA/'templates.json'),
                               read(DATA/'catalogue.json'),selection)
    data=read(DATA/'prices.json')
    cliques=data['cliques']
    eq={t:[] for t in data['tight']}
    assert len(eq)==len(cliques)==2968 and set(chosen)<=set(eq)
    for j,C in enumerate(cliques):
        assert C and len(set(C))==len(C) and len(set(chosen).intersection(C))==1
        assert all(0<=r<len(masks) and all((masks[r]>>w)&1 for w in C) for r in C)
        for v in C:
            if v in eq:eq[v].append(j)
    sol=solve(eq,len(cliques))
    result=[]
    for group,d in zip(cliques,sol,strict=True):
        m=lcm(*(x.denominator for x in d.values()))
        values=[(t,int(x*m)) for t,x in d.items()]
        result.append((group,values,m))
    declared=selection['result']
    goal=Counter({int(k):int(z) for k,z in declared['coefficients'].items()})
    assert sum((Counter(weights[t]) for t in chosen),Counter())==goal
    assert all(h%5==0 and 0<=h<350 and v>0 for h,v in goal.items())
    assert absolute_test(weights,result,declared['lower'],goal)
    print('PASS polynomial price terms',sum(map(len,sol)),flush=True)


if __name__=='__main__':main()
