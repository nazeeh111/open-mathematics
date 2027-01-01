"""Physical replay for the complete boundary-shuffle encoder and reader."""
from collections import Counter
from itertools import product
from random import Random
from shuffle_cells import encode,decode,bound_bits

assert __debug__
rng=Random(386)
stats=Counter()

def wheel(a,b,i,j,mirror=False):
    T=[(0,0,b,a),(b,0,a,b),(a,b,b,a),(0,a,a,b)]
    return [(i+(a+b-x-w if mirror else x),j+y,w,h) for x,y,w,h in T]


def wheels(a,b):
    k=(a*b-1)//(a+b)+1
    m=k*(a+b)
    return (m,m,a,b),[t for i,j in product(range(k),repeat=2)
                       for t in wheel(a,b,i*(a+b),j*(a+b),bool(rng.randrange(2)))]


def strips(a,b,blocks):
    p=a*b
    n=a+b
    T=[]
    for i in range(blocks):
        x=i*p
        # Rows of unequal heights. The height is p+a+b.
        if i%2==0:heights=[a]*(b+1)+[b]
        else:heights=[b]*(a+1)+[a]
        rng.shuffle(heights)
        y=0
        for h in heights:
            w=p//h
            T.extend((x+j,y,w,h) for j in range(0,p,w))
            y+=h
    # A terminal missing tile or several makes a genuine dirty band.
    T.pop(len(T)//3)
    return (p*blocks,p+n,a,b),T


def corner(a,b):
    p=a*b
    T=[]
    for i in range(0,p,b):
        for j in range(0,p,a):
            T.append((i,j,b,a))
    # A final row and column pinwheel. Both vacancy coordinates are
    # separated from all four walls.
    T.extend((i,p,b,a) for i in range(0,p,b))
    T.extend((i,p+a,a,b) for i in range(0,p,a))
    T.extend((p,j,a,b) for j in range(0,p,b))
    T.extend((p+a,j,b,a) for j in range(0,p,a))
    T.extend(wheel(a,b,p,p,True))
    return (p+a+b,p+a+b,a,b),T


def separated():
    # One side of a 39-by-42 missing rectangle lies on the
    # first marked row, at y=42. The window below has no holes.
    a,b=13,14
    P=a*b
    tiles=[(x,y,a,b) for x,y in product(range(0,P,a),range(0,P,b))
           if not (39<=x<78 and 42<=y<84)]
    return (P,P,a,b),tiles


def alternate(reverse):
    a,b=13,14
    P=a*b
    T=[]
    y=0
    for h in ([b,a] if reverse else [a,b])+[a]*b:
        w=P//h
        T.extend((x,y,w,h) for x in range(0,2*P,w))
        y+=h
    del T[-3]
    return (2*P,y,a,b),T


def terrain(dims,T):
    W,H,a,b=dims
    state=[(1<<W)-1 for _ in range(H)]
    for x,y,w,h in T:
        assert {w,h}=={a,b} and 0<=x<=W-w and 0<=y<=H-h
        row=((1<<w)-1)<<x
        for j in range(y,y+h):
            assert state[j]&row==row
            state[j]^=row
    return state


def run(label,data):
    dims,T=data
    X=dims+(len(T),)
    initial=terrain(dims,T)
    W,H,a,b=dims
    pre,post={},{}
    code=encode(*X,T,pre)
    print('encoded',label,X,'bytes',len(code),pre,flush=True)
    out=decode(*X,code,post)
    assert out is not None
    assert pre==post
    assert initial==terrain(dims,out)
    assert decode(*X,b'') is None
    assert decode(*X,b'\xff'*len(code)) is None
    assert decode(*X,bytearray(code)) is None
    assert (len(code)-1)*8<pre['data bits']<=len(code)*8
    assert pre['data bits']<=bound_bits(*X)
    if pre.get('tiny cells',0):
        assert pre['short columns']>=pre['tiny cells']
    if label=='corner':
        assert decode(*X,code[:-1]) is None
        assert decode(*X,code+b'\0') is None
        if pre['data bits']%8:
            assert decode(*X,code[:-1]+bytes([code[-1]|1])) is None
    if label=='separators':
        assert pre['exceptional cells']>0
    stats.update(pre)
    stats['tiles']+=len(T)
    stats['changed completions']+=set(T)!=set(out)
    stats['cases']+=1
    print('accepted',label,'changed',len(set(T)-set(out)),flush=True)
    return code


if __name__=='__main__':
    # The lower guard must fire before allocating a table on this board.
    # Here K=182, so a vacancy-only guard would be insufficient.
    n=1<<160
    assert decode(n,182,13,14,n-1,b'\0'*8000) is None
    run('separators',separated())
    assert run('order AB',alternate(False))==run('order BA',alternate(True))
    assert stats['changed completions']>=1
    run('wheels',wheels(13,14))
    run('corner',corner(13,15))
    run('rows',strips(13,14,2))
    run('adaptive',corner(24,29))
    print('PASS',dict(stats))
