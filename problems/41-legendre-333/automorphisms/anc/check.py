"""Rebuild the two order-668 matrices of Table A2 and the offset width-four version."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from math import comb
from itertools import permutations
import argparse
import os
import subprocess
import tempfile
import norms

if not __debug__:raise SystemExit('Run with assertions enabled.')
HERE=Path(__file__).resolve().parent

def decode(s,n):
    a=[1-2*int(c) for c in f'{int(s,16):0{4*len(s)}b}']
    assert len(a)>=n and all(v==1 for v in a[n:])
    return a[:n]

def pack(s):
    return sum(1<<i for i,t in enumerate(s)if t==-1)

def group(n,u,v):
    if n==166:return (u+v)%n
    return ((u//41)^(v//41))*41+(u+v)%41

def inv(n,x):
    if n==166:return -x%n
    return (x//41)*41+(-x)%41

def signs(n,raw):
    words=[decode(s,n) for s in raw]
    assert list(map(sum,words))==([2,0,0,0] if n==166 else [14,-18,-2,-12])
    for k in range(n):
        a=sum(t*w[group(n,i,k)] for w in words for i,t in enumerate(w))
        assert a==(4*n if k==0 else -4 if n==166 else -12 if k<41 else 4)
    if n==164:
        assert [sum(w[i]*w[41+i]*w[82+i]*w[123+i] for i in range(41)) for w in words]==[39,39,39,41]
    return words

def frame(n,d,e):
    if n==166:
        D=['+++-','--+-','-+--','+---']
        E=['---+','--+-','-+--','+---']
        def nums(s):return [1 if c=='+'else -1 for c in s]
        return list(zip(*(nums(s) for s in D))),list(map(nums,E))
    D,E=([decode(s,16)for s in row.split()]for row in (d,e))
    for w in D+E:
        assert all(sum(w[i:i+4])==0 for i in range(0,16,4))
    return D,E

def build(words,D,E,offset):
    n=len(words[0]);b=668-4*n
    q=len(D[0])//4
    assert (q,b)in ((1,4),(4,12)) and len(D)==len(E)==b and (n==166 or offset==0)
    # In the four-by-four core use the reverse after each off-diagonal
    # block. Between indices 1,2,3 first transpose the group matrix.
    order=[[1,2,3,4],[-2,1,4,-3],[-3,-4,1,2],[-4,3,-2,1]]
    reverse=[group(n,inv(n,y),offset%n)for y in range(n)]
    base=[[group(n,inv(n,x),y)for y in range(n)]for x in range(n)]
    def block(f,g,x,y):
        code=order[f][g]
        t=y if f==g else reverse[y]
        i=base[t][x]if f!=g and f*g else base[x][t]
        return (1 if code>0 else -1)*words[abs(code)-1][i]
    core=[pack(block(f,g,x,y)for g in range(4)for y in range(n))for f in range(4)for x in range(n)]
    def expand(row):
        return pack(v for v in row for _ in range(n//q))
    border=[]
    for u in E:
        e=expand(u)
        prod=[4*n-2*(e^k).bit_count()for k in core]
        corner=[]
        for v in D:
            col=expand(v)
            val=sum(h*(1-2*((col>>i)&1))for i,h in enumerate(prod))
            assert abs(val)==4*n
            corner.append(-val//(4*n))
        border.append(pack(corner)|(e<<b))
    rows=border+[pack(col[(q*i)//n]for col in D)|(r<<b)for i,r in enumerate(core)]
    assert len(rows)==668 and all(0<=r<2**668 for r in rows)
    assert all((x^y).bit_count()==334 for x,y in combinations(rows,2))
    return rows

def matrices(rows):
    a=signs(166,rows[:4]);b=signs(164,rows[4:8])
    for w,offset in ((a,0),(a,-1),(b,0)):
        d,e=frame(len(w[0]),*rows[8:])
        yield build(w,d,e,offset)

def near(h,limit):
    # If two pair products agree up to a sign except for at most limit
    # entries, they agree up to a sign on one of limit+1 disjoint chunks.
    # Canonicalize the sign independently in every chunk.
    result=set()
    pairs=[(h[i]^h[j],i,j)for i in range(668)for j in range(i)]
    for j in range(limit+1):
        lo=668*j//(limit+1)
        stop=668*(j+1)//(limit+1)
        mask=2**(stop-lo)-1
        seen={}
        for i,(z,a,b)in enumerate(pairs):
            q=(z>>lo)&mask;k=min(q,q^mask)
            if k not in seen:seen[k]=i;continue
            old=seen[k]
            if type(old)is int:old=seen[k]=[old]
            for t in old:
                x,c,d=pairs[t]
                m=(x^z).bit_count()
                if min(m,668-m)<=limit:
                    assert len({a,b,c,d})==4
                    result.add((tuple(sorted((a,b,c,d))),min(m,668-m)))
            old.append(i)
    return result

def sizes(d):
    """Enumerate multisets of positive color counts in a nonconstant block."""
    possible=[i for i in range(1,d)if i*(i-1)%(d-1)==0]
    def complete(prefix,r):
        if r==0:yield tuple(prefix)
        for k in possible:
            if k>r or prefix and k<prefix[-1]:continue
            if all(k*u%(d-1)==0 for u in prefix):
                yield from complete(prefix+[k],r-k)
    return list(complete([],d))


def arithmetic():
    parts={9:[(1,8)],37:[(1,36),(9,28)],111:[(1,110),(11,100),(45,66),(55,56)],
           333:[(1,332),(84,249)]}
    for d,lists in parts.items():assert sizes(d)==lists
    def options(d,b,bound):
        for p in parts[d]:
            for letters in permutations(range(-b,b+1,2),len(p)):
                t=sum(v*w for v,w in zip(p,letters))
                if abs(t)<=bound:yield (p,letters,t)
    assert list(options(37,1,37)) and not list(options(37,1,18))
    assert {abs(t)for _,_,t in options(37,3,17)}=={1}
    assert [(l,t)for p,l,t in options(37,9,1)if t==1]==[((-3,1),1)]
    assert {abs(t)for _,_,t in options(111,1,17)}=={1}
    assert [(l,t)for p,l,t in options(111,3,1)if t==1]==[((-1,1),1)]
    assert all((m*4+t)%167 for m in range(1,217)if 216%m==0
               for t in range(1,49)if 48%t==0)
    assert [m for m in range(1,145)if 144%m==0 and m%37==1]==[1]
    assert [m for m in range(1,334,37)if pow(m,9,333)==1]==[1,112,223]
    print('Color counts and group arithmetic checked',flush=True)


def run_blocks(data):
    with tempfile.TemporaryDirectory()as temp:
        exe=Path(temp)/'blocks'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        str(HERE/'blocks.cpp'),'-o',str(exe)],check=True)
        result=subprocess.check_output([str(exe)],input=data)
    rows=[list(map(int,line.split()))for line in result.splitlines()]
    assert len(rows)==8
    for i,(n,k,c,w,h)in enumerate(rows):
        assert n==(166 if i<4 else 164) and k==1+i%4
        assert c==8*sum(comb(j*n-1,k-1)for j in range(1,5))
        assert w==[82,57,49,2,73,54,47,0][i]
        assert h==(32 if i==7 else 0)
        print('Block test',n,k,c,w,h,flush=True)


def check_arrays(data,short):
    records=data.decode().splitlines()
    assert len(records)==10
    for i,h in enumerate(matrices(records)):
        b=12 if i==2 else 4
        print('Checked all row pairs',b,'columns in border, version',i,flush=True)
        if short:continue
        sets=near(h,b)
        hist=Counter(d for _,d in sets)
        if b==4:
            assert sets=={((0,1,2,3),4)}
        else:
            separate={s for s,d in sets if min(s)>=12}
            assert separate=={tuple(12+164*f+41*r+j for r in range(4))
                              for f in range(4)for j in range(41)}
            assert all(max(s)<12 or s in separate for s,d in sets)
            assert hist=={4:9,8:14,12:164}
        assert len(sets)%37
        print('Direct four-row test',len(sets),dict(hist),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--short',action='store_true',
                   help='omit just the three comparisons of all pairs of row products')
    args=p.parse_args()
    data=(HERE/'blocks.txt').read_bytes()
    arithmetic()
    norms.verify()
    run_blocks(data)
    check_arrays(data,args.short)
