"""Independent scalar-character and raw-coordinate checks for exponent eight."""
from pathlib import Path
import json
def ff(a,b):
    out=(a if b&1 else 0)^((a<<1) if b&2 else 0)
    return out^(7 if out&4 else 0)
def entries(x):return [(x>>i)&3 for i in (0,2,4,6)]
def det(v):
    a,b,c,d=entries(v);return ff(a,d)^ff(b,c)
def mm(x,y):
    a,b,c,d=entries(x);e,f,g,h=entries(y)
    return (ff(a,e)^ff(b,g))|((ff(a,f)^ff(b,h))<<2)|((ff(c,e)^ff(d,g))<<4)|((ff(c,f)^ff(d,h))<<6)
def mul(x,y):return x[0]^mm(x[1],y[0]),mm(x[1],y[1])
I=65;e=(0,I)
def generate(size):
    gens={32:[(16,I),(64,I),(0,69)],96:[(16,I),(64,I),(0,69),(0,20)],
          15360:[(I,I),(0,69),(0,45)]}[size]
    group=[e];ids={e:0}
    for x in group:
        for g in gens:
            y=mul(x,g)
            if y not in ids:ids[y]=len(group);group.append(y)
    assert len(group)==size
    return group,ids
folder=Path(__file__).parent
def local(size):
    group,ids=generate(size);m=size
    f,h=(int(v,16) for v in json.loads((folder/f'local-dual-{size}.json').read_text()))
    ch=lambda i: ((f>>i)&1)+2*((h>>i)&1)
    a=[ch(i) for i in range(m)]
    B=[[0]*m for _ in range(m)]
    for j in range(m):
        for i in range(j):
            B[i][j]=ch(m+j*(j-1)//2+i);B[j][i]=-B[i][j]
    def one(x):
        return sum(a[i] for i in x),sum(B[i][j] for k,i in enumerate(x) for j in x[k+1:])
    bad=0
    for q in group:
        qq=mul(q,q)
        if mul(qq,qq)!=e or (q[1]==I and det(q[0])):continue
        bad+=1;ps=[e,q,qq,mul(qq,q)]
        orb=[[ids[mul(p,u)] for p in ps] for u in group]
        for i,s in enumerate(orb):
            v,c=one(s)
            assert (v+c)%4==0 and (2*v)%4==0
            for j,t in enumerate(orb[:i]):
                same=sum(B[u][v] for u,v in zip(s,t))
                assert (2*same)%4==0
                cross=sum(B[s[k]][t[l]]+B[t[k]][s[l]] for k in range(4) for l in range(k+1,4))
                assert (same+cross)%4==0
        # Explicit check for all conjugation increments.
        assert all(sum(B[u][j] for u in s)%2==0 for s in orb for j in range(m))
    z=ids[I,I];v,c=one([0,z,0,z]);assert (v+c)%4==2
    print(f'Local order {size}: dual kills all coefficients for {bad} bad elements; target value 2.')
def affine_action(q,i):
    v,h=q;a,b,c,d=entries(v);x,y=entries(h)[:2],entries(h)[2:]
    k=i%16;u=k&3;w=k>>2
    tr=(a,c) if i<16 else (b,d)
    return (i//16)*16+(ff(x[0],u)^ff(x[1],w)^tr[0])+4*(ff(y[0],u)^ff(y[1],w)^tr[1])
def paired():
    group,ids=generate(15360);m=32;D=528;total=[0]*D
    def vector(w,q):
        letters=[]
        for _ in range(4):
            letters.extend(w);w=[(affine_action(q,i),n) for i,n in w]
        out=[0]*D
        for k,(i,s) in enumerate(letters):
            out[i]+=s
            for j,t in letters[k+1:]:
                if i==j:continue
                a,b=sorted((i,j))
                out[m+b*(b-1)//2+a]+=(1 if i<j else -1)*s*t
        return out
    src=[[(0,1),(16+j,1)] for j in range(16)]+[[(i,1),(16,1)] for i in range(1,16)]
    data=json.loads((folder/'paired.json').read_text())
    for n,tag,q,i,j in data:
        x=group[q];xx=mul(x,x)
        assert mul(xx,xx)==e and (x[1]!=I or not det(x[0]))
        u,v=src[i],src[j]
        if tag=='shear':
            out=vector(u,x);r=[0]*D
            for j,_ in v:
                for i in range(m):
                    if i!=j:
                        aa,bb=sorted((i,j));r[m+bb*(bb-1)//2+aa]+=2*out[i]
        else:
            rev=lambda word:[(i,-s) for i,s in reversed(word)]
            w={'one':u,'two':u+u,'pair':u+v,'comm':rev(u)+rev(v)+u+v}[tag]
            r=vector(w,x)
        for k,u in enumerate(r):total[k]+=n*u
    goal=vector([(0,1),(16,1)],(I,I))
    assert all((a-b)%4==0 for a,b in zip(total,goal))
    print(f'Paired 32-point Q model: {len(data)} raw terms agree in all {D} coordinates.')
if __name__=='__main__':local(32);local(96);paired()
