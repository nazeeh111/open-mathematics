"""Reproduce the 17 by 11 example and the exact stream lengths in the paper."""
import marked_lines as ml
from replay_marked import occupation

X=(17,11,2,3,31)
SMALL=[(0,0),(2,0),(4,0),(6,0),(11,0),(13,0),(15,0),(9,2),
       (0,3),(2,3),(7,3),(15,5),(0,6),(2,6),(7,6),(15,8)]
WIDE=[(8,0),(4,3),(11,3),(14,3),(4,5),(9,5),(12,5),
      (4,7),(9,7),(12,7),(0,9),(3,9),(6,9),(9,9),(12,9)]


def board():
    T=[(x,y,2,3,1,1) for x,y in SMALL]+[(x,y,3,2,1,1) for x,y in WIDE]
    R=ml.wk.reduce_pallet(*X)
    U=occupation(R.core,T)
    assert set((x,y) for x in range(17) for y in range(11))-U.keys()=={(8,2)}
    vertical={box for (x,y),box in U.items() if x in (5,11)}
    extra={box for (x,y),box in U.items() if y==2 and 6<=x<11}-vertical
    assert len(vertical)==10 and len(extra)==2
    print('vertical',sorted(vertical))
    print('horizontal',sorted(extra))
    return T,U


def main():
    T,U=board()
    S=ml.Scheme.make(ml.wk.reduce_pallet(*X).core)
    word=ml.encode(*X,T)
    read=ml.Bits(S.d,word)
    holes,occupied=ml.record(S,read)
    assert len(occupied)==72 and holes=={(8,2)}
    out=ml.decode(*X,word)
    assert out and len(out)==31
    final=occupation(ml.wk.Instance(*X),out)
    assert U.keys()==final.keys() and all(occupied[p]==final[p] for p in occupied)
    print('hex',word.hex(),'bits',read.i,'cap',S.cap)
    for x in (5,11):
        start,phases,bits=ml.scan(S,U,0,x,(0,11))
        print('vertical',x,'start',start,'phase',phases,'bits',bits)
    for y in range(11):
        L=U[5,y][0]+U[5,y][2]
        R=U[11,y][0]
        start,phases,bits=ml.scan(S,U,1,y,(L,R))
        print('row',y,'limits',L,R,'start',start,'phase',phases,'bits',bits)
    print('PASS')


if __name__=='__main__':main()
