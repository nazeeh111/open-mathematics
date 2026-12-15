"""Check the compatibility lemma with separate auxiliary codes in each strip."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from outside import a,b,ball,bits,masks,points,require

EXPECTED={
    7:(13120,123520),
    8:(1940,10320),
    9:(160,480),
    10:(8,12)
}


def halo(words):
    mask=0
    for x in points(words):
        mask|=ball(x)
    return mask


def options(active,neighborhoods):
    """Select one endpoint on each edge, forbidding a hit on both colors."""
    def extend(depth,labels,on,off):
        if depth==len(active):
            require(on and off,'every endpoint is dominated')
            yield labels,on,halo(on)
            return
        j=active[depth]
        u,v=neighborhoods[j],neighborhoods[10+j]
        if not (on&v or off&u):
            yield from extend(depth+1,labels,on|u,off|v)
        if not (on&u or off&v):
            yield from extend(depth+1,labels|(1<<j),on|v,off|u)
    return extend(0,0,0,0)


def run():
    # check.py regenerates the forty admissible relative maps, including
    # all maps passing seven of the ten preliminary tests.
    _,ys=masks()
    require(len(ys)==1944,'auxiliary list')
    views=[]
    for y in ys:
        Y=bits(y)
        h=[Y&ball(x) for x in a+b]
        require(all(h),'maximality')
        live=sum(1<<j for j in range(10) if not (h[j]&h[j+10]))
        if live.bit_count()>=7:
            views.append((live,h))
    require(Counter(mask.bit_count() for mask,_ in views)=={7:320,8:160,9:40,10:4},
            'edge counts')
    for k in range(7,11):
        count=pairs=0
        for active in combinations(range(10),k):
            mask=sum(1<<j for j in active)
            states=[z for live,h in views if live&mask==mask for z in options(active,h)]
            count+=len(states)
            for (x,_,region),(y,body,_) in combinations(states,2):
                if not region&body:
                    require(x^y==mask,'a complementary coloring is forced')
                    pairs+=1
        require(EXPECTED[k]==(count,pairs),'strip counts')
        print('PASS',k,count,'states',pairs,'separated pairs',flush=True)


if __name__=='__main__':
    run()
