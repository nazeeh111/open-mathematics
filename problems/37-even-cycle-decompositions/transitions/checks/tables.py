from itertools import product, combinations
from collections import Counter

def pairbits(x):
    return tuple(x[0]^x[j] for j in (1,2,3))

bits=(0,1)
representatives={pairbits(x) for x in product(bits,repeat=4) if sum(x)%2==0}
assert len(representatives)==4
masks=(frozenset(),frozenset([0]),frozenset([1]),frozenset([0,1]))
responses=[]
for A in product(masks, repeat=3):
    hits={triple for triple in representatives if any(bit in offers for bit,offers in zip(triple,A))}
    coherent=any(sum(triple)%2==0 for triple in product(*A))
    if all(A):
        assert coherent == (hits==representatives)
    for port_weights in product(bits,repeat=4):
        adjusted=[{a^change for a in offers} for offers,change in zip(A,pairbits(port_weights))]
        port_total=sum(port_weights)%2
        possible=any(sum(x)%2==port_total and all(b in offers for b,offers in zip(pairbits(x),adjusted)) for x in product(bits,repeat=4))
        assert coherent==possible
    if not all(triple in hits for triple in representatives if any(triple)):
        continue
    E=(0,0,0) in hits
    for mask in range(8):
        D={i for i in range(3) if mask>>i&1}
        if any(not A[i] for i in D):
            continue
        U=all(len(A[i])==2 or D-{i} for i in range(3))
        if (not E or not all(A)) and not U:
            continue
        if not E and len(D)<2:
            continue
        responses.append((A,D,E))
counts=Counter()
for (A,D,E),(B,F,G) in product(responses,repeat=2):
    joins=any(a&b for a,b in zip(A,B)) or any(i!=j for i in D for j in F)
    counts[(E,G,joins)]+=1
    if not joins:
        assert E!=G
        odd_choices,other,otherD=(F,A,D) if E else (D,B,F)
        assert len(odd_choices)>=2
        assert all(1 not in other[i] and not (otherD-{i}) for i in odd_choices)
print(len(responses),counts)
for b in range(0,12,2):
    for i in range(3):
        for j in range(3-i):
            c=2-i-j
            if b+2*i>=6 and b+2*j>=6:
                assert b>=4
                if b==4:
                    assert i==j==1 and c==0
                if b==6 and i==0:
                    assert c<3
            if b+2*i>=12 and b+2*j>=12:
                assert b==10 and i==j==1
print('cut placements pass')
for rows,cols in ((7,7),(7,8),(8,9),(12,13)):
    V=set(product(range(rows),range(cols)))
    N={(r,c):{((r+i)%rows,(c+j)%cols) for i,j in ((0,1),(0,-1),(1,0),(-1,0))} for r,c in V}
    def conn(S):
        remainder=set(S)
        todo=[remainder.pop()]
        while todo:
            new=N[todo.pop()]&remainder
            todo.extend(new)
            remainder-=new
        return not remainder
    seen=Counter()
    for u in range(1,5):
        for v in range(1,6-u):
            box=list(product(range(u),range(v)))
            for k in range(max(u,v),len(box)+1):
                for cells in combinations(box,k):
                    Z=set(cells)
                    if len({x for x,y in Z})<u or len({y for x,y in Z})<v or not conn(Z):
                        continue
                    out=V-Z
                    b=sum(len(N[z]&out) for z in Z)
                    if b>10:
                        continue
                    seen[(k,b)]+=1
                    assert b>4 or k==1
                    if k>=4:
                        assert 6-b+sum(len(N[z]&Z)//2 for z in out)<=0
                    if k>=2:
                        assert 6-b+sum(len(N[z]&out)//2 for z in Z)<=2
    print((rows,cols),seen)
