"""Collect a class-two normal-closure word in the filtered algebra.

The compact value is always checked by literal multiplication, so the
certificate verifier does not depend on this collection procedure.
"""
def bits(v):
    while v:
        b=v&-v;yield b.bit_length()-1;v^=b
def collect(nodes,target):
    seeds=[q[1:] for q in nodes if q[0]=='bad'];n=len(seeds)
    letters=sorted({q[2] for q in nodes if q[0]=='conjcomm'});k=len(letters)
    def combine(x,y):
        l,h,p,a,b=x; ll,hh,pp,aa,bb=y
        p^=pp
        for i in bits(ll):p^=(l&~((2<<i)-1))<<(n*i)
        return l^ll,h^hh^(l&ll),p,a^aa,b^bb
    values=[];i=0
    for tag,*args in nodes:
        if tag=='bad':
            v=1<<i,0,0,0,0;i+=1
        elif tag=='product':v=combine(values[args[0]],values[args[1]])
        elif tag=='square':v=combine(values[args[0]],values[args[0]])
        else:
            assert tag=='conjcomm'
            l,h,p,a,b=values[args[0]];j=letters.index(args[1])
            v=0,0,0,l<<(n*j),a<<(n*k*j)
        values.append(v)
    l,h,p,a,b=v
    return dict(target=target,seeds=seeds,letters=letters,powers=[((l>>i)&1)+2*((h>>i)&1) for i in range(n)],
                pairs=[divmod(j,n) for j in bits(p)],
                commutators=[list(reversed(divmod(j,n))) for j in bits(a)],
                iterated=[[j%n,(j//n)%k,(j//n)//k] for j in bits(b)])
