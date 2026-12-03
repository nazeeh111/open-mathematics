"""Bit-parallel three-site error span certificate for the seven-site seed family."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path

SITES=range(7)
TRIPLES=tuple(combinations(SITES,3))
GEN=(29,39,78)
POW=tuple(3**i for i in SITES)
ALL=(1<<128)-1
LO=int('00ff'*8,16)


def toggle(bits):
    return ((bits&LO)<<8)|((bits>>8)&LO)


def digits(n):
    return tuple((n//p)%3 for p in POW)


TRITS=tuple(map(digits,range(3**7)))


def binary_masks():
    span={0:0}
    for g in GEN:
        span.update({x^g:0 for x in span})
    for g in (127,1,2,4,8,16,32,64):
        if g not in span:
            bit=len(span)//8
            span.update({x^g:s^bit for x,s in span.items()})
    assert span[127]==1 and len(span)==128
    out=[]
    for S in TRIPLES:
        masks=[0,0]
        words=[sum(v<<i for i,v in zip(S,word)) for word in product(range(2),repeat=3)]
        for u,v in product(words,repeat=2):
            t=sum(((v&g).bit_count()%2)<<j for j,g in enumerate(GEN))
            masks[v.bit_count()%2] |= 1<<(8*span[u]+t)
        out.append(masks)
    return out


def edge_masks(graph):
    evens=[0]*2187
    odds=[0]*2187
    for S,(pos,neg) in zip(TRIPLES,binary_masks()):
        cols=[tuple(int(j==i) for j in SITES) for i in S]+[graph[i] for i in S]
        # Phases are unnecessary here, so signs of the graph generators
        # do not change the image subspace.
        image={(0,)*7}
        for v in cols:
            image={tuple((a+t*b)%3 for a,b in zip(h,v)) for h in image for t in range(3)}
        assert len(image)==729
        for h in image:
            idx=sum(a*b for a,b in zip(h,POW))
            evens[idx]|=pos
            odds[idx]|=neg
    return [a|b for a,b in zip(evens,odds)],[a&b for a,b in zip(evens,odds)]


def translations(c):
    # Separably translate the seven base-three digits.
    result=[0]
    for q,u in zip(POW,TRITS[c]):
        result=[a+q*((t+u)%3) for t in range(3) for a in result]
    return result


def reach(present,double,c):
    plus=translations(c)
    before=[0]*2187
    for i,j in enumerate(plus):
        before[j]=i
    covered=[a|toggle(double[i]) for a,i in zip(double,before)]
    for rounds in range(7):
        if all(v==ALL for v in covered):return 279936,rounds
        new=[v|(p&toggle(covered[j]))|toggle(present[i]&covered[i])
             for v,p,i,j in zip(covered,present,before,plus)]
        if new==covered:break
        covered=new
    return sum(v.bit_count() for v in covered),rounds


def main():
    counts=Counter()
    for line in Path(__file__).with_name('seed_inputs.txt').read_text().splitlines():
        if line.startswith('#'):continue
        cls,placement,raw,r,n,*selectors=line.split()
        graph=[[0]*7 for _ in SITES]
        for (i,j),w in zip(combinations(SITES,2),raw):
            graph[i][j]=graph[j][i]=int(w)
        p,d=edge_masks(graph)
        assert len(selectors)==int(n)
        hist=Counter(reach(p,d,int(c)) for c in selectors)
        counts.update(hist)
        print(cls,placement,sorted(hist.items()),flush=True)
    assert counts == {(279936, 1): 6784}
    print('overall:',sorted(counts.items()))


if __name__=='__main__':
    main()
