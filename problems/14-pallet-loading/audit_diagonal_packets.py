"""Physical replay for diagonal-packets.tex. Run with Python 3.10+."""
from collections import Counter
from itertools import permutations, product
from random import Random

from diagonal_packets import Board, Packet, read, verify
from aligned_gaps import ring, Ring, tied_ring


def replay(reader, A, B, a, b, n):
    seen = bytearray(A*B)
    for i in range(n):
        x,y,u,v = reader.tile(i)
        assert sorted((u,v)) == sorted((a,b))
        assert 0 <= x <= A-u and 0 <= y <= B-v
        for j in range(y,y+v):
            off=j*A+x
            seen[off:off+u] = bytes([1])*u
    assert seen.count(1)==n*a*b
    return {i for i,val in enumerate(seen) if not val}


def cycle(weights):
    """Positions and both possible cycle directions in the corridor figure."""
    p = [8,7,1,5,4,3,2,6,0]
    return [Packet(3*sum(w for w,z in zip(weights,p) if z<v),
                   4*sum(weights[:j]),1,1,weights[j])
            for j,v in enumerate(p) if weights[j]] + [
                Packet(27,16,-1,1),Packet(37,16,1,1),
                Packet(12,36,1,-1),Packet(12,49,1,1)]


def fig(counts):
    b = Board(136,139,9,7)
    w = b.encode([Packet(0,0,1,1,5)])
    assert len(w) == 41
    assert w == "0"*25 + "1" + "0"*12 + "101"
    print("Five diagonal positions", w)
    pack = read(136,139,9,7,300,w)
    assert pack.tile(0) == (0,0,7,9) and pack.tile(299) == (129,130,7,9)
    holes = replay(pack,136,139,9,7,300)
    assert sorted((u%136,u//136) for u in holes)==[(27*i,28*i-1) for i in range(1,5)]
    counts["drawn tiles"] += 300
    for wrong in (w+"0",w[:-1],w[:-3]+"100",w[0:27]+"2"+w[28:],None,[],w+"\n"):
        assert not verify(136,139,9,7,300,wrong)
    for n in [0,-1,301,True,2.0]:
        assert not verify(136,139,9,7,n,w)
    b = Board(681,688,17,13)
    for weights in [[1]*9,[1,2,0,1,1,1,2,0,1],[1,0,2,1,1,1,0,2,1]]:
        word = b.encode(cycle(weights))
        assert len(word) == (288 if all(weights) else 248)
        p = read(681,688,17,13,2120,word)
        holes = replay(p,681,688,17,13,2120)
        counts["cycle tiles"] += 2120
        print("Cycle",len(word),"bits, vacancies",sorted((u%681,u//681) for u in holes))
        assert len(holes)==8
        assert not verify(681,688,17,13,2121,word)


def single(a,b,sg,n):
    l,h = (3,4) if sg==1 else (4,3)
    W,H = a*l*n+sg,b*h*n-sg
    return W,H,12*n*n


def orientations(counts):
    rng = Random(550)
    for k,sg,flags in product(range(2,5), (1,-1), range(4)):
        a,b = 4*k+1,3*k+1
        if sg==-1:
            a,b=b,a
        j = 2*k+1
        W,H,N = single(a,b,sg,j)
        A,B = (W,H) if flags<2 else (H,W)
        u,v = (a,b) if not flags%2 else (b,a)
        board = Board(2*A+1,2*B,2*u,2*v,flags)
        bits = board.encode([Packet(0,0,sg,sg,j)])
        p = read(2*A+1,2*B,2*u,2*v,N,bits)
        assert len(replay(p,2*A+1,2*B,2*u,2*v,N))==4*(j-1)+2*B
        assert read(2*A+1,2*B,2*u,2*v,N-1,bits).tile(N-2)==p.tile(N-2)
        counts["scaled tiles"] += N
    for bits,sg in product((80,512,2048), (1,-1)):
        k=(1<<bits)+7
        a,b=4*k+1,3*k+1
        if sg<0:
            a,b=b,a
        n=2*k+1
        W,H,N=single(a,b,sg,n)
        word=Board(W,H,a,b).encode([Packet(0,0,sg,sg,n)])
        p=read(W,H,a,b,N,word)
        assert not verify(W,H,a,b,N+1,word)
        for i in [0,11,12,N//2,N-1]+[rng.randrange(N) for _ in range(16)]:
            x,y,w,h=p.tile(i)
            assert sorted((w,h))==sorted((a,b)) and 0<=x<=W-w and 0<=y<=H-h
            counts["large addresses"]+=1
        print(bits,"input exponent",sg,"sign",len(word),"bits,",N.bit_length(),"count bits")


def reject(counts):
    args=(136,139,9,7)
    b=Board(*args)
    # Send all permutations, including invalid ones, through the bit reader.
    ans=Counter()
    for pi in permutations(range(5)):
        flat="".join(format(3*x,'04b')+format(4*y,'05b')+'00'+'0001'
                     for y,x in enumerate(pi))
        word="00"+format(5,'024b')+flat
        ok=verify(*args,300,word)
        ans[ok]+=1
        if ok:
            assert len(replay(read(*args,300,word),*args,300))==4
            counts["permutation tiles"]+=300
    print("Raw permutation words",ans)
    assert min(ans[True],ans[False])>0
    assert sum(ans.values())==120
    assert not verify(*args,300,"00"+"1"*b.limit.bit_length())


def rings(counts):
    for a,b in [(3,5),(4,7),(6,7),(7,9),(9,7)]:
        P=a*b
        for r,s in product(range(1,min(a,b)),repeat=2):
            for e,f in product((-1,1),repeat=2):
                x,y = [next(v for v in range(P) if (v+e*z)%a==(v+f*z)%b==0)
                       for z in (r,s)]
                for l in range(3):
                    W,H=x+P*l,y+P*(2-l)
                    if W*H<=r*s:
                        continue
                    g=ring(W,H,a,b,r,s)
                    if not g:
                        counts["aligned refusals"]+=1
                        continue
                    N=(W*H-r*s)//P
                    assert len(g)<=8
                    p=Ring(W,H,a,b,N,r,s)
                    if r+s==min(a,b) and (r,s)==((a-1,1) if a<b else (1,b-1)):
                        q=tied_ring(W,H,a,b,N)
                        assert p.panels==q.panels
                        counts["ties"]+=1
                    holes=replay(p,W,H,a,b,N)
                    assert len(holes)==r*s
                    xs={x%W for x in holes}
                    ys={x//W for x in holes}
                    assert (len(xs),len(ys))==(r,s)
                    counts["rings"]+=1
                    counts["ring tiles"]+=N


def run():
    counts=Counter()
    fig(counts)
    orientations(counts)
    reject(counts)
    rings(counts)
    print(dict(counts))


if __name__=="__main__":
    run()
