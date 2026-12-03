"""Check the matched edge of each doubled one-vertex extension of a directed triangle."""
from collections import Counter


def double(rows):
    n=len(rows)
    out=[0]*(2*n+1)
    def add(a,b):
        out[a]|=1<<b
    for i in range(n):
        add(i,n+i)
        add(n+i,2*n)
        add(2*n,i)
        for j in range(n):
            if rows[i]>>j&1:
                add(i,j)
                add(n+i,n+j)
                add(j,n+i)
                add(n+j,i)
    return out


def cycles(rows):
    counts=Counter()
    def walk(root,v,free,length):
        if rows[v]>>root&1:
            counts[length]+=1
        options=free&rows[v]
        while options:
            bit=options&-options
            options-=bit
            walk(root,bit.bit_length()-1,free^bit,length+1)
    for root in range(len(rows)):
        walk(root,root,((1<<len(rows))-1)^((2<<root)-1),1)
    return counts


def apex_paths(rows):
    apex=len(rows)-1
    counts=Counter()
    # Enumerate paths starting at the apex; reverse all arcs for paths ending there.
    for reverse in (False,True):
        if reverse:
            rows=[sum(1<<j for j,r in enumerate(rows) if r>>i&1) for i in range(len(rows))]
        def extend(v,free,h):
            counts[h]+=1
            options=free&rows[v]
            while options:
                bit=options&-options
                options-=bit
                extend(bit.bit_length()-1,free^bit,h+1)
        extend(apex,(1<<apex)-1,0)
    return counts


if __name__=='__main__':
    base=[2,4,1]
    c=apex_paths(double(base))
    assert all(c[h]>0 and c[h]%2==0 for h in range(7))
    expected=[-c[h]//2 for h in range(7)]
    for mask in range(8):
        extension=[r+(0 if mask>>i&1 else 8) for i,r in enumerate(base)]+[mask]
        g=double(extension)
        assert all(r.bit_count()==4 for r in g)
        before=cycles(g)
        g[3]^=1<<7
        g[7]^=1<<3
        after=cycles(g)
        assert [after[l]-before[l] for l in range(3,10)]==expected
    print("extensions",8,"changes at lengths 3 through 9",*expected)
