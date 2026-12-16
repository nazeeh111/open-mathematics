"""Independent check of the affine coefficient test. Only the TeX table is data.
Ordinary polynomials over F_2 are ints with bit i equal to the coefficient of z^i.
Construct columns from the unreversed equation. No solver import.
"""
from pathlib import Path
from functools import reduce
from collections import Counter
from operator import xor
import re

if not __debug__:
    raise RuntimeError('enable assertions')


def exps(n):
    while n:
        low = n & -n
        yield low.bit_length()-1
        n ^= low

def J(n):
    return (1 << n) - 1

def rev(n, width):
    assert n >> width == 0
    return sum(1 << (width-1-i) for i in exps(n))

def mul(x, y):
    if x.bit_count() > y.bit_count():
        x,y=y,x
    return reduce(xor,(y << i for i in exps(x)),0)

def div(x, y):
    q = 0
    while x.bit_length() >= y.bit_length():
        i=x.bit_length()-y.bit_length()
        q ^= 1 << i
        x ^= y << i
    assert x == 0
    return q

def carry(x, y):
    # Floor of each ordinary convolution coefficient divided by two, modulo two.
    out = parity = 0
    for i in exps(x):
        out ^= parity & (y << i)
        parity ^= y << i
    return out

def F(r,m):
    d=2*r+1
    p=2*d*m
    a=p-r-1
    b=p+r
    w=b-d-1
    K=3
    L=1 | (1<<d)
    S=J(p) ^ (1<<a) ^ (1<<b)
    G=mul(K,L)
    Q=div(S,G)
    Qs=rev(Q,w+1)
    H=K ^ (1<<(r+1))
    Hs=rev(H,d+2)
    U=mul(Q,H)
    V=mul(Q,Hs)
    assert (U | V)==S and (U & V)==0 and V>>b==1
    P=(K << (r+1)) ^ J(d)
    M0=div((1<<d) ^ mul(Q,P), L)
    assert M0.bit_length() <= w
    Ac=carry(Q,H)
    Cc=carry(Q,Hs)
    width=b+2
    def project(M):
        # Multiply the unreversed identity by K, remove the low zeros,
        # assert the high zeros, then reverse in the actual equation width.
        assert not M & J(r+1)
        return rev(mul(K,M) >> (r+1),width)
    def sym(j):
        return (1<<j) | (1<<(d+1-j))
    columns={('u',j):project(Hs<<j) for j in exps(U)}
    columns.update({('v',j):project(H<<j) for j in exps(V)})
    columns.update({('w',j):project(mul(Q,sym(j)<<(r+1))) for j in range(r+2)})
    assert len(columns)==p+r+2
    constant=project(mul(Ac,Hs) ^ mul(Cc,H) ^ M0 ^ mul(Q,J(d+1)))

    # Independently evaluate the displayed forward RHS from its closed form
    # to control both the widths and the polynomial reversals in the TeX.
    Z=sum(1<<(2*d*j) for j in range(m))
    Jodd=sum(1<<(d*j) for j in range(2*m-1))
    assert mul(K,Q) == mul(J(d),Z) ^ (1<<a)
    assert mul(K,Qs) == 1 ^ (mul(J(d),Z)<<(r+1))
    assert Qs ^ (Q<<(r+1)) == J(p)
    assert mul(K,M0) == Q ^ (Z << (r+1)) ^ (mul(K,Jodd)<<d)
    right=(Qs << (3*r+4)) ^ (Z << (5*r+3)) ^ (mul(K,Jodd) << (4*r+2))
    right ^= mul(1 ^ (mul(J(d),Z)<<(r+1)), J(d+1) << (r+2))
    assert right==project(M0 ^ mul(Q,J(d+1)))
    assert right.bit_length() <= b+2
    assert rev(Ac,b+1)==carry(Qs,Hs) and rev(Cc,b+1)==carry(Qs,H)
    for j in range(r+2):
        assert columns['w',j] == mul(mul(K,Qs),sym(j))
    for j in exps(U):
        assert columns['u',j] == (mul(K,H) << (b-j)) >> (r+1)
    for j in exps(V):
        assert columns['v',j] == (mul(K,Hs) << (b-j)) >> (r+1)
    return width,columns,constant

def verify_sum(cols,c,y):
    odd=[label for label,val in cols.items() if (y & val).bit_count()%2]
    par=(y & c).bit_count()%2
    assert not odd and par==1
    return len(odd),par

def test_span(cols,c,selected):
    # Columns indexed by sign bits and W variables are vectors of equations.
    # Keep only selected coordinates, seek membership of the inhomogeneous
    # column. If inconsistent, construct a dual witness, a subset of rows.
    basis={}
    def reduce_by_basis(x):
        for i,v in basis.items():
            if (x>>i) & 1:
                x ^= v
        return x
    for x in cols.values():
        z=reduce_by_basis(x & selected)
        if z:
            basis[z.bit_length()-1]=z
    e=reduce_by_basis(c & selected)
    if not e:
        return len(basis),0
    # Put a one in an offending free coordinate of the dual, and propagate.
    y=e & -e
    for i,v in reversed(list(basis.items())):
        if (v & y).bit_count() & 1:
            y ^= 1 << i
    assert (y & selected) == y
    verify_sum(cols,c,y)
    return len(basis),y

def read_offsets():
    table=Path(__file__).with_name('swaps.tex').read_text().split(r'\label{tab:ends}',1)[1]
    data=table.split(r'\midrule',1)[1].split(r'\bottomrule',1)[0].strip().splitlines()
    assert len(data)==6
    offsets={0:[],1:[]}
    for i,row in enumerate(data):
        fields=re.findall(r'\$([-,0-9]+)\$',row)
        assert len(fields)==3 and int(fields[0])==i
        for parity in (0,1):
            offsets[parity].extend((i,int(h)) for h in fields[parity+1].split(','))
    return offsets

def test():
    offs=read_offsets()
    print('Columns calculated from exact polynomial division before reversal.')
    print('Table columns: r m width nrows min_t max_t odd_vars constant')
    for r in (32,33,34,35,63,64,101,108):
        for m in (1,3,5,9):
            width,cols,c=F(r,m)
            rows=[i*r+h for i,h in offs[r%2]]
            assert len(rows)==len(set(rows)) and 0<=min(rows)<=max(rows)<width
            y=sum(1<<t for t in rows)
            nvar,par=verify_sum(cols,c,y)
            print(r,m,width,len(rows),min(rows),max(rows),nvar,par)



def section(r,m):
    n=5*r+3
    width,cols,c=F(r,m)
    if m==1:
        assert width==n+1
        # Each column, constant included, is a multiple of 1+z.
        assert all(x.bit_count()%2==0 for x in [*cols.values(),c])
    short={(k,width-2-j if k!='w' else j):v & J(n)
           for (k,j),v in cols.items() if v & J(n)}
    return short,c & J(n)



def check_short():
    for r in range(2,34):
        a=section(r,1)
        assert a==section(r,3)==section(r,5)
        rank,rows=test_span(*a,J(5*r+3))
        assert bool(rows)==(r!=6)
        print(r,5*r+3,rank,rank+bool(rows),list(exps(rows)) if rows else 'consistent')
    print('First 5r+3 equations identical after renaming original sign sites by their reversed indices.')
    print('Only r=6 survives for 2<=r<=33. Final m=1 equation redundant.')


def q(j):
    # Q* = D/(1+z) over F2 up to j=58, with D=1+z^7 J_13 Z.
    assert j<=58
    return sum(i==0 or 7<=i<=19 or 33<=i<=45 for i in range(j+1))%2

def add_one_end():
    target=(15,16,19,20,23,24,27,29,31,33,35,37,39,42,43,46,47,50,51)
    variables=Counter()
    fixed=Counter()
    for t in target:
        for letter,outer,inner in (('A',(0,2,7,8),(7,13,14)),('C',(7,8,13,15),(0,1,7))):
            for shift in outer:
                j=t+7-shift
                h=sum(q(j-s) for s in inner)
                fixed[letter]+=h//2
                if h%2:
                    variables[letter,j]+=1
        fixed['z22Q*']+=q(t-22)
        fixed['z33Z']+=t==33
        fixed['z26KJ']+=t in (26,27,39,40)
        for k in [0,*range(7,20),*range(33,46)]:
            j=t-k
            fixed['Dz8J']+=8<=j<=21
            if 0<=j<=14:
                variables['W',min(j,14-j)]+=1
    assert all(v%2==0 for v in variables.values())
    assert sum(fixed.values())%2==1
    print('r=6, odd m>=3, t =',target)
    print('Coefficient counts for fixed terms',dict(fixed),'sum',sum(fixed.values()))
    print('Variable multiplicities',sorted(variables.items()))
    print('Every variable coefficient vanishes. Constant = 1.')
if __name__=='__main__':
    test()
    check_short()
    add_one_end()
