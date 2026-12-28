"""Check the local lag formula on all sign triples and both full arrays."""
from itertools import product

if not __debug__:raise RuntimeError("Enable assertions.")


def uniform(p,q):
    # Evaluate the integer per-lag contribution BEFORE reduction modulo 3.
    return p*q//3 if abs(p)==3 or abs(q)==3 else 0


def check(a,b):
    triples=list(product((-1,1),repeat=3))
    def depth(x):
        return x.index(-sum(x)) if abs(sum(x))==1 else 0
    mixed=other=0
    for x,y,k in product(triples,triples,range(3)):
        p,q=sum(x),sum(y)
        direct=sum(x[i]*y[(i+k)%3]for i in range(3))
        z=depth(y)-depth(x)-k
        u=uniform(p,q)
        if abs(p*q)==1:
            mixed+=1
            assert direct==p*q*(4*(z%3==0)-1)
        else:
            other+=1
            assert direct==u
        assert (direct-u+p*q*z*z)%3==0
    assert (mixed,other)==(108,84) and uniform(-1,-3)==1
    assert (b[0],b[75])==(-1,-3)

    for r in (a,b):
        def term(d):
            return sum(uniform(p,r[(i+d)%111])for i,p in enumerate(r))
        for d in range(111):
            assert term(d)==term(10*d)==term(100*d)
        # Build a nonstationary lift, and compare differences of the
        # actual correlations with both moment tests for every lag.
        R=[r[(37*t+75*j)%111]for t in range(3)for j in range(37)]
        assert all(R[37*(i%3)+i%37]==r[i]for i in range(111))
        alpha=[(j*j+j//4+2*t)%3 for t in range(3)for j in range(37)]
        def sign(i):
            k=37*(i%3)+i%37
            p=R[k]
            return p//3 if abs(p)==3 else (-p if i%9//3==alpha[k]else p)
        word=[sign(i) for i in range(333)]
        assert any(word[10*i%333]!=v for i,v in enumerate(word))
        assert [sum(word[i::111])for i in range(111)]==list(r)
        c=[sum(w*word[i-d]for i,w in enumerate(word))for d in range(333)]
        def model(d):
            q=0
            for i,p in enumerate(R):
                t,j=divmod(i,37)
                h=(t+d%3)%3*37+(j+d)%37
                z=alpha[h]-alpha[i]-(t+d%3>=3)-d%9//3
                q-=p*R[h]*z*z
            return q
        q=list(map(model,range(333)))
        for i in range(333):
            assert (c[i]-term(i)-q[i])%3==0
            j=i*10%333
            assert (c[i]-c[j]-q[i]+q[j])%3==0
        print('Uniform term at (0,1)',term(75),'tested all 333 lag differences',flush=True)
    print('Verified',mixed,'mixed and',other,'other triple-lag cases.',flush=True)


if __name__=='__main__':
    import json
    from pathlib import Path
    ((template,),_)=json.loads(Path(__file__).with_name('pairs.json').read_bytes())
    check(template[5],template[4])
