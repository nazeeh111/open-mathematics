"""A simultaneous nonunit transfer modeled on the four-list example in Diagonal packets."""
from several_residues import Problem,Box,Certificate
from verify_several_residues import literal
from collections import Counter


def layout(j,sign,enlarged=False,extra=False):
    a,b=4*j+2*sign,3*j+2*sign
    P=Problem.tight(a*(27+b)+2*sign,b*(36+a)-2*sign,a,b)
    if extra:
        P=Problem(P.W,P.H,a,b,3,3,P.left,P.right,P.bottom,P.top,P.n)
    i,l=P.left,P.right
    assert P.X==27+b and P.Y==36+a and i==P.bottom and l==P.top
    seq=[(8,0,1),(6,1,2),(5,3,1),(4,4,1),(3,5,1),(1,6,2),(0,8,1)] if enlarged else [
         (x,y,1) for y,x in enumerate((8,7,1,5,4,3,2,6,0))]
    z=[Box(3*x,4*y,i,l,i,l,m) for x,y,m in seq]
    z.extend((Box(P.X-3,16,i,l,i,l),Box(12,P.Y-4,i,l,i,l)))
    for horizontal in (True,False):
        cap,step=(a,P.U) if horizontal else (b,P.Z)
        order=sorted(range(4 if extra else 3),key=lambda t:t*step%cap)
        x,y,phase=(27,16,l) if horizontal else (12,36,l)
        while phase!=i:
            nxt=order[(order.index(phase)+1)%len(order)]
            box=Box(x,y,phase,nxt,i,l) if horizontal else Box(x,y,i,l,phase,nxt)
            w,h=P.rectangle(box)
            z.append(box)
            if horizontal: x+=w
            else: y+=h
            phase=nxt
        assert (x==P.X-3 if horizontal else y==P.Y-4)
    return Certificate(P,z)


def cycles():
    c=Counter()
    for j in range(7,24,2):
        for sign in (1,-1):
            for extra in (False,True):
                first=layout(j,sign,False,extra)
                last=layout(j,sign,True,extra)
                assert first.horizontal==last.horizontal
                old,M=literal(first)
                new,N=literal(last)
                assert M==N and len(old)==len(new)==32 and old!=new
                assert len(last.boxes)+2==len(first.boxes)
                c['cycles']+=1
                c['tiles']+=first.P.n+last.P.n
                c['changed holes']+=len(old-new)
                if j==7 and sign==1 and not extra:
                    print(first.P,first.horizontal,M,len(first.boxes),len(last.boxes),sorted(old-new),sorted(new-old))
    print(dict(c))



def one_turn():
    """Two tilings of the last full period square give distinct common increments."""
    from several_residues import edges,forced_matrix
    count=0
    for d in range(2,6):
        for t in range(2,7):
            for sign in (-1,1):
                a=d*(t+3)+1
                b=a+sign*d
                m=t+1
                P=Problem.tight(a*m+sign*d+a*b,b*m-sign*d+a*b,a,b)
                base=[Box(0,0,P.left,P.right,P.bottom,P.top,m)]
                xx,yy=edges(P.G,a,P.U),edges(P.J,b,P.Z)
                def path(start,order):
                    i=next(i for i,(l,r) in enumerate(order) if l==start)
                    return order[i:]+order[:i]
                X,Y=path(P.right,xx),path(P.top,yy)
                x=m
                for i,r in X:
                    base.append(Box(x,0,i,r,P.bottom,P.top))
                    x+=(r-i)*P.Z%b
                y=m
                for k,l in Y:
                    base.append(Box(0,y,P.left,P.right,k,l))
                    y+=(l-k)*P.U%a
                all_types=[]
                for i,r in X:
                    x=m+sum((v-u)*P.Z%b for u,v in X[:X.index((i,r))])
                    for k,l in Y:
                        y=m+sum((v-u)*P.U%a for u,v in Y[:Y.index((k,l))])
                        all_types.append(Box(x,y,i,r,k,l))
                first=Certificate(P,base)
                second=Certificate(P,base+all_types)
                gaps,table=literal(first)
                assert (gaps,table)==literal(second)
                _,minimum,turns=forced_matrix(P,table)
                assert first.horizontal==minimum and second.horizontal==minimum+a*b and turns>=1
                count+=1
                if d==2 and t==2 and sign==1:
                    print('period square',P,first.horizontal,second.horizontal,turns)
    print('paired full turns',count)


if __name__=='__main__':
    cycles()
    one_turn()
