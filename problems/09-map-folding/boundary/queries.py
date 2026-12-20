from random import Random
from flat import outlines
from pathlib import Path
def bits(word,val):
    x=val
    a,b=[],[]
    for symbol in word:
        y=x^(symbol=='W')
        a.extend((y^(symbol=='N'),x))
        b.append(y^(symbol=='S'))
        x=y^(symbol=='E')
    return ''.join(map(str,a+[x]+b))

def probe(word,cc):
    n=len(word)+1
    anchor=0
    d=True
    raw='R'
    for char in word:
        if char in 'EW':
            raw+='C' if (char=='E')==d else 'R'
            d=not d
        else:raw+=char
    raw=raw+'R'+raw[:0:-1].translate(str.maketrans('CR','RC'))
    L=len(raw)+1
    R=2*L+1
    hi=n+2*n*R**3
    count=7*R*R
    def addr(i,j,s):return n+((anchor*R+i)*R+j)*R+s+L
    def test(p,a,on,children):
        if a>=count:return
        for c in set([rnd.randrange(hi),*children]):
            if not (0<=c<=hi):continue
            yield (cc,p,a,c),(hi,count,int(on),int(c in children) if on else None)
    for i in range(n-1):
        yield from test(i+1,0,True,[])
    for anchor,T in enumerate(raw):
        ok=T=='R' and sum(c in 'RC' for c in raw[:anchor])%2==0
        yield from test(0,anchor,ok,[*range(1,n),addr(0,L,0)] if ok else [])
        if not ok: continue
        w='CC'+raw[anchor+1:]+raw[:anchor]
        assert w in list(outlines(word))
        for trial in range(45):
            i=rnd.randrange(L)
            j=rnd.randint(i+1,L)
            if sum(c in 'RC' for c in w[i:j])%2!=1: continue
            a=sum(c in 'RC' for c in w[:i])%2==0
            u,b=(i,j-1) if a else (j-1,i)
            p=rnd.choice([0,0,-L,L,1,-1])
            z=rnd.randint(i,j)
            t=rnd.randint(-L,L)
            h=addr(i,j,p)
            s=0 if i==1 else p
            yield from test(h,0,j==i+1 and s==0 and w[i]=='C',[])
            nxt=0 if i==0 else s+(-1 if w[b]=='N' else 1)
            yield from test(h,1,w[b] in 'NS' and (not i and not s or i!=0 and abs(nxt)<=L),
                            [addr(i+1-a,j-a,nxt)])
            yield from test(h,2,w[b] in 'NS' and w[u]==w[b] and s==0,[addr(i+1,j-1,0)])
            yield from test(h,3,i==1 and w[u] in 'NS',[addr(i+a,j-1+a,0)])
            carry=t if i==1 else s
            yield from test(h,4+7*z+7*R*(t+L),i<z<j-1 and w[z]=='R',[addr(i,z,carry if a else 0),addr(z+1,j,0 if a else carry)])
            yield from test(h,5+7*z+7*R*(t+L),w[u]=='R' and s==0 and i<z<j,
                            [addr(i+a,z,t),addr(z,j-1+a,-t)])
            yield from test(h,6+7*z,w[b]=='R' and i<z<j,
                            [addr(i+1-a,z,s if a else 0),addr(z,j-a,0 if a else s)])
if __name__=='__main__':
 if not __debug__: raise RuntimeError('Assertions are required')
 import sys
 rnd=Random(431)
 testwords=['','ENWS','NEWS','SEWS','NWENWSE','SEEWEWEWN','EEEE','WSNSNNSE']
 cases=[c for w in testwords for v in [0,1] for c in probe(w,bits(w,v))]
 if len(sys.argv)==1:
    for q,ans in cases:print(*q)
 else:
    lines=Path(sys.argv[1]).read_text().splitlines()
    assert len(cases)==len(lines),(len(cases),len(lines))
    for line,(q,ans) in zip(lines,cases):
        actual=tuple(map(int,line.split()))
        assert len(actual)==4 and all(a==b or b is None for a,b in zip(actual,ans)),(q,ans,actual)
    print(len(lines),'correct responses')
