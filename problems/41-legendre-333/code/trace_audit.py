"""Separate interval and parity implementation for the trace certificates."""
from fractions import Fraction
import traces


def inverse(b):
    M=[[u%2 for u in r]+[int(j==i)for j in range(36)]for i,r in enumerate(b)]
    for k in range(36):
        j=next(j for j in range(k,36)if M[j][k])
        M[j],M[k]=M[k],M[j]
        for i,v in enumerate(M):
            if i!=k and v[k]:M[i]=[l^r for l,r in zip(v,M[k])]
    assert all(v[j]==int(i==j)for i,v in enumerate(M)for j in range(36))
    return [v[36:]for v in M]
def prod(x,y):return sum(u*v for u,v in zip(x,y))
def orth(b,b2):
    inv=inverse(b2)
    gram=[];diagonal=[]
    Q=1<<22
    for w in b:
        vec=[Fraction(t)for t in w[:18]+w[18:]+[x-y for x,y in zip(w[:18],w[18:])]]
        row=[]
        for v,h in zip(gram,diagonal):
            m=prod(vec,v)/h
            row.append(m*Q//1)
            vec=[a-m*y for a,y in zip(vec,v)]
        gram.append(vec);h=prod(vec,vec);diagonal.append(h)
        y=[prod(w,c)%2 for c in zip(*inv)]
        assert all((prod(y,c)-v)%2==0 for v,c in zip(w,zip(*b2)))
        val=sum(j<<i for i,j in enumerate(y))
        yield list(w)+[h*Q//2,val]+row
def replay(cache):
    data=traces.read()
    for d in [4,5,6,1,3,2]:
        row=data[str(d)]
        b0,b1=row['basis']
        lines=[[d],*orth(b0,b1),*orth(b1,b0)]
        inp=''.join(' '.join(map(str,r))+'\n'for r in lines).encode()
        f=cache.folder/f'audit-trace-{d}.in'
        f.write_bytes(inp)
        out=cache.job(f'audit-trace-{d}',[cache.compile('check_trace')],stdin=f)
        result=out.read_bytes()
        vals=[list(map(int,s.split()))for s in result.splitlines()]
        assert len(vals)==2 and all(v[:2]==[d,i] for i,v in enumerate(vals))
        if d<=3:
            for i,s in enumerate(row['jobs'][0]['summary']):
                t=s.split()
                assert int(t[4])==vals[i][3]+1 and int(t[5])==vals[i][2]and vals[i][4]==0
        else:
            assert vals[0][3]==(54 if d==6 else 0) and not vals[1][3]
            assert d!=6 or vals[0][2]==334
        print('trace cross-check',d,'passed')
