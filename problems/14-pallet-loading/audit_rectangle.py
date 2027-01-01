"""One rectangular puncture, arbitrary residue signs and nonrectangular collars."""
from itertools import product
from collections import Counter
from random import Random
import winding as w
from audit_labeled import shape,exact,check
from stair_reader import points
rng=Random(7829)
stats=Counter()


def generated(b,r,s):
    # Four arms, assigning each of the corner squares to one of its neighbors.
    for assignment in product([0,1],repeat=4):
        sw,se,ne,nw=assignment
        tiles=[]
        for i,j,k in [(0,sw,nw),(r+b,se,ne)]:
            if (s+(k+j)*b)%2:break
            tiles+=[(i,t,b,2) for t in range(b*(1-j),b+s+b*k,2)]
        else:
            for i,j,k in [(0,sw,se),(s+b,nw,ne)]:
                if (r+(2-j-k)*b)%2:break
                tiles+=[(t,i,2,b) for t in range(b*j,2*b+r-b*k,2)]
            else:return tiles
    raise ArithmeticError((r,s))


def test(F,b,hole,good=None):
    if good is None:good=next(exact(F,2,b),None) is not None
    trace=[]
    t=w.one_rectangle(F,b,hole,trace=trace)
    check((t is not None)==good,(b,hole,good,trace,F))
    if good:
        check(shape(t)==F and len(t)*2*b==len(F))
        stats['positive']+=1
        stats['reaches core']+=int(any(k=='core' for k,_ in trace))
        stats['has peeled slots']+=int(any(k!='core' for k,_ in trace))
    else:
        stats['negative']+=1
        stats['negative after search']+=int(bool(trace))


def main():
    for b in (3,5,7,9):
        for r,s in product(sorted(set([1,2,b-2,b-1,b+1,b+2])),repeat=2):
            T=generated(b,r,s)
            F=shape(T)
            hole=b,b,r,s
            expected=set(points((0,0,2*b+r,2*b+s)))-set(points(hole))
            check(F==expected and len(T)*2*b==len(F))
            test(F,b,hole,True)
            add=[(-2,1,2,b),(-4,2,2,b),(b-1,-2,b,2)]
            test(F|shape(add),b,hole,True)
            stats['odd/odd' if r%2 and s%2 else 'even dimension']+=2
        print('Frames',b,dict(stats),flush=True)
    for b in (3,5):
        for W,H in product(range(3,10),repeat=2):
            for r in range(1,W-1):
                for s in range(1,H-1):
                    if r%b==0 or s%b==0 or (W*H-r*s)%(2*b):continue
                    for x,y in {(1,1),((W-r)//2,(H-s)//2)}:
                        hole=x,y,r,s
                        F=set(points((0,0,W,H)))-set(points(hole))
                        test(F,b,hole)
                        stats['exact decisions']+=1
        print('Small',b,dict(stats),flush=True)
    print('PASS',dict(stats))

if __name__=='__main__':main()
