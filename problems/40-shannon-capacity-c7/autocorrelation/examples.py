"""Check the finite examples of Proposition 2.2 in integer arithmetic."""
from collections import Counter
from itertools import combinations, product


def check(m, code, shift):
    assert len(set(code))==len(code)
    k=(m-1)//2
    def distance(a,b):
        return min((a-b)%m, (b-a)%m)
    for x,y in combinations(code,2):
        assert any(distance(i,j)>1 for i,j in zip(x,y,strict=True))
    counts=Counter()
    for x,y in product(code,repeat=2):
        d=tuple(sorted(distance(i+s,j) for i,j,s in zip(x,y,shift,strict=True)))
        counts[d]+=1
    value=sum(n*k**sum(d)*(2*k-1)**(len(d)-sum(d))
              for d,n in counts.items() if max(d)<=1)
    return value,len(code)*(2*k-1)**len(shift),counts


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # All first-power tests including the two-word and path constraints.
    tests=0
    for mask in range(1,1<<7):
        code=[(j,) for j in range(7) if mask>>j&1]
        if any((j+1)%7==i for (i,),(j,) in product(code,repeat=2)):
            continue
        for t in range(7):
            v,c,_=check(7,code,(t,))
            assert v<=c
            tests+=1
    assert tests==196
    v,c,w=check(7,[(0,),(2,),(4,)],(-1,))
    assert v==c and w=={(1,):5,(2,):1,(3,):3}
    print('Seven-cycle first-power tests',tests)
    code=[(0,0),(2,0),(4,1),(2,2),(4,3),(6,3),(0,5),(5,5)]
    v,c,w=check(7,code,(1,1))
    assert w=={(0,1):4,(0,3):6,(1,1):18,(1,2):4,(1,3):8,
               (2,2):5,(2,3):12,(3,3):7}
    assert (v,c)==(222,200)
    print('Seven-cycle square',v,'>',c)
    v,c,w=check(5,[(i,2*i%5)for i in range(5)],(1,0))
    assert v==50>45==c
    for k in range(4,13):
        code=list(product(range(0,2*k,2),repeat=2))
        code.remove((0,2*k-2))
        v,c,w=check(2*k+1,code,(-1,-1))
        assert v>c and w[1,1]==(2*k-1)**2-3
    print('Square counterexamples passed for odd cycle lengths 5 through 25')
