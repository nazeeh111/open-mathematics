"""Enumerate real full-spark seven-row chirotopes via rank three complement."""
import itertools as it
from functools import lru_cache
I=range(7)
S=list(it.combinations(I,3))
B=list(it.combinations(I,4))
@lru_cache(None)
def signed(i,j,k):
    return S.index(tuple(sorted((i,j,k)))),(-1)**sum([i>j,i>k,j>k])
def relations():
    for v in I:
        for u in it.combinations([i for i in I if i!=v],4):
            a,b,c,d=u
            yield [(signed(v,a,b),signed(v,c,d),1),
                   (signed(v,a,c),signed(v,b,d),-1),
                   (signed(v,a,d),signed(v,b,c),1)]
def candidates():
    # The first 15 triples contain zero. At each extension test all newly determined relations.
    options=[(1,)*15]
    R=list(relations())
    for r in range(15,len(S)):
        tests=[t for t in R if max(k for (i,_),(j,_),_ in t for k in [i,j])==r]
        next_list=[]
        for prior in options:
            for s in [1,-1]:
                z=prior+(s,)
                if all(abs(sum(z[i]*z[j]*x*y*f for (i,x),(j,y),f in t))!=3 for t in tests):
                    next_list.append(z)
        options=next_list
    return set(options)

def normalforms(z,first_only=False):
    # For each choice of first and second point the signs at other points
    # and their linear order are forced up to the two choices below.
    def t(i,j,k):
        h,w=signed(i,j,k)
        return w*z[h]
    for a,b in it.permutations(I,2):
        for sa in [1,-1]:
            sign={a:sa,b:1}
            for i in I:
                if i not in sign:
                    sign[i]=sa*t(a,b,i)
            other=[x for x in I if x not in [a,b]]
            def larger(i,j):
                return sa*sign[i]*sign[j]*t(a,i,j)<0
            order=[a,b]+sorted(other,key=lambda i:sum(larger(i,j) for j in other if j!=i))
            if not all(not larger(i,j) for i,j in it.combinations(order[1:],2)):
                raise ArithmeticError('inconsistent rank two order')
            q=tuple(t(order[i],order[j],order[k])*sign[order[i]]*sign[order[j]]*sign[order[k]] for i,j,k in S[15:])
            for rev in [1,-1]:
                yield (1,)*15+tuple(rev*r for r in q)
            if first_only:return

def classes():
    allz=candidates()
    while allz:
        z=max(allz)
        group=set(normalforms(z))
        if z not in group or not group<=allz:
            raise ArithmeticError('invalid orbit')
        yield z,group
        allz-=group

def complement(signs):
    return tuple((-1)**sum(s)*signs[B.index(tuple(sorted(set(I)-set(s))))] for s in S)

def dual(z):
    return tuple((-1)**sum(b)*z[S.index(tuple(sorted(set(I)-set(b))))] for b in B)
def code(z):
    return ''.join('+' if x>0 else '-' for x in z[15:])
if __name__=='__main__':
    cl=list(classes())
    print('counts',sum(len(f) for z,f in cl),len(cl))
    for i,(z,f) in enumerate(cl):print(i,code(z),len(f))
