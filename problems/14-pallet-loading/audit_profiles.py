from audit_interleaved_layers import Counter, lru_cache, il, check_tiles

def compact_schedules(P,R,H,a,b):
    """Exact interval relaxation after downward compaction of all start times.

    Width capacity is P*R, with interval demands R and P. A y-coordinate is
    a sum of a's and b's by longest-path compaction in the vertical direction.
    All multiplicities at all such starts are tried. The bitmap has one bit
    per (horizontal,vertical) count.
    """
    stride=1+R*(H//b)
    times=sorted({i*a+j*b for i in range(H//a+1)
                  for j in range((H-i*a)//b+1) if i*a+j*b<=H-a})+[H]

    @lru_cache(None)
    def rec(step,h,v):
        y=times[step]
        if y==H:
            return 1
        next_y=times[step+1]
        free=P*R-R*sum(s for _,s in h)-P*sum(s for _,s in v)
        hh=tuple((t,s) for t,s in h if t>next_y)
        vv=tuple((t,s) for t,s in v if t>next_y)
        bits=0
        for k in range(free//R+1):
            hn=hh+(((y+a,k),) if k and y+a>next_y else ())
            for l in range(((free-k*R)//P if y+b<=H else 0)+1):
                vn=vv+(((y+b,l),) if l and y+b>next_y else ())
                bits |= rec(step+1,hn,vn) << (k*stride+l)
        return bits

    bits=rec(0,(),())
    rec.cache_clear()
    mask=sum(1 << (k*stride) for k in range(1+P*(H//a)))
    return [(((bits>>l)&mask).bit_length()-1)//stride for l in range(stride)]


def deeper():
    stats=Counter()
    for U in range(3,7):
        for P in range(2,{3:9,4:7,5:6,6:5}[U]):
            for R in range(P+1,min(2*P+2,15)):
                for m in range(1,3 if P<=4 and U<=4 else 2):
                    d=m*U+1
                    for j in range(m+1):
                        J=d+j
                        bounds=compact_schedules(P,R,U*J,U,d)
                        for l,best in enumerate(bounds):
                            got=P*J-il._minimum(P,R,U,m,j,l)[0]
                            assert got==best,(P,R,U,m,j,l,got,best)
                            stats["maxima"]+=1
                        stats["profile pairs"]+=1
                        stats["interior"]+=1<R%P<P-1
    print("Independent axis profiles",stats,flush=True)
    stats=Counter()
    for W,H,a,b in [(66,32,8,11),(30,26,5,7),(42,24,3,7),
                    (20,14,2,5),(30,13,3,5),(20,16,2,5)]:
        try:
            P,R,U,J,m,j,kind,Q=il._data(W,H,a,b)
        except NotImplementedError:
            raise AssertionError((W,H,a,b))
        bounds=compact_schedules(P,R,H,a,b)
        for l,best in enumerate(bounds):
            assert il.maximum(W,H,a,b,l)==best
            z=W,H,a,b,best,l
            plan=il.solve(*z)
            check_tiles(z,plan,read_all=True)
            stats["optimal plans"]+=1
        stats["boards"]+=1
    print("Illustrative boards",stats,flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    deeper()
