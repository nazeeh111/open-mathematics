"""Check stored outputs for order-three affine permutations at length 333.

This verifies counts obtained without searching, every final projected
response, the trace list and the two joint tables. Use replay.py to
repeat the enumerations and check that no output is missing.
"""
from pathlib import Path
from collections import Counter
from itertools import product
from math import gcd, comb, isqrt
from functools import cache
from hashlib import sha256
import json,lzma
import joint,direct,rectangles

if not __debug__:raise SystemExit("Run with assertions enabled.")
HERE=Path(__file__).resolve().parent
HASH="511c154b5b027a88e23b34323f61cef5276a3620b4f9eccda3529d6e3e916d8d"

def read():
    raw=(HERE/"records.json.xz").read_bytes()
    assert sha256(raw).hexdigest()==HASH
    return json.loads(lzma.decompress(raw))

def square(x):return sum(t*t for t in x)

def ac(x):
    return [sum(a*x[j-h]for j,a in enumerate(x))for h in range(len(x))]

def norm(v):
    m=sorted(v)[1]
    return tuple(x-m for x in v)

def exponents(x):
    return [x[pow(2,i,37)] for i in range(36)]

def centered(x):
    return tuple(t-sorted(x[j%12::12])[1] for j,t in enumerate(x))

def margin(x):
    assert len(x)==37 and all(v%2 and abs(v)<=9 for v in x) and sum(x)==1
    r=ac(x)
    assert r[0]<=613 and all(r[j]==r[10*j%37]for j in range(37))
    z=centered(exponents(x))
    assert not any(t%2 for t in z)
    return tuple(t//2 for t in z)

def largest(z):return max(tuple(z[i:]+z[:i])for i in range(len(z)))

def rotate(x):return min(tuple(x[i*j%37]for i in range(37))for j in range(1,37))

def orbit_count(k):
    # Count the fixed patterns of every cyclic shift. A period g
    # not divisible by nine identifies the three entries of each orbit.
    t=0
    for shift in range(36):
        g=gcd(36,shift)
        if g%9 or k%(36//g):continue
        m=k//(36//g)
        t+=sum(comb(g//3,i)*6**i*comb(m+i-1,2*i-1)for i in range(1,min(g//3,m)+1))
    assert t%36==0
    return t//36

def margins(D):
    rows=D['families']
    assert len(rows)==487 and rows==sorted(rows)
    seen=set()
    for k,z,x in rows:
        assert tuple(z)==margin(x)==largest(z)
        assert k==sum(map(abs,z)) and 1<=k<=8
        assert tuple(z)not in seen
        seen.add(tuple(z))
    assert len(D['margins'])==8
    for k,(visited,orbits,simple,kept,singular)in enumerate(D['margins'],1):
        assert orbits==orbit_count(k) and simple<=orbits<=visited
        assert singular==0 and kept==sum(j==k for j,z,x in rows)
    print('Order 37', [r[1]for r in D['margins']], [r[3]for r in D['margins']])
    return [[0]*36]+[z for k,z,x in rows]

@cache
def row_sums():
    triples=[(a,b,1-a-b)for a,b in product(range(-19,20,2),repeat=2)if abs(1-a-b)<=19]
    return [u for u in triples if any(square(u)+square(v)==446 for v in triples)]

@cache
def block_coeffs():
    rows=[w for w in product(range(-3,4),repeat=3)
          if w==norm(w) and sum(map(abs,w))<=3]
    assert len(rows)==37
    out=Counter()
    for a,b,c in product(rows,repeat=3):
        z=norm(tuple(sum(col)for col in zip(a,b,c)))
        out[z,sum(map(abs,a+b+c))]+=1
    return out

def counts(inputs):
    table=block_coeffs()
    results=[0]*9
    for z in inputs:
        f=[1]+[0]*8
        for j in range(12):
            w=tuple(z[j::12])
            f=[sum(x*table[w,k-r] for r,x in enumerate(f[:k+1]))for k in range(9)]
        results=[x+y for x,y in zip(f,results)]
    return results

def last111(records,inputs,verbose=False):
    possible=row_sums()
    assert len(possible)==90
    count=Counter()
    hits=[]
    for h,k,z,Q in records:
        assert len(z)==len(Q)==111 and 0<=h<len(inputs)
        assert max(map(abs,Q))<=432 and sum(map(abs,z))==k
        assert z[0]==z[37]==z[74]==0
        for j in range(1,37):
            for t in range(3):
                a=tuple(z[(37*t+75*j*x)%111]for x in (1,10,26))
                assert norm(a)==a and sum(map(abs,a))<=3
        base=[sum(z[j::37])for j in range(37)]
        assert centered(exponents(base))==tuple(inputs[h])
        assert not any(sum(Q[i::j])for j in [3,37] for i in range(j))
        assert all((Q[i]-Q[i%3])%37==0 and (Q[i]-Q[i%37])%3==0 for i in range(111))
        assert all(Q[j]-Q[j*10%111]==111*(z[j]-z[j*10%111])-37*(base[j%37]-base[(j*10)%37])
                   for j in range(111))
        # Reconstruct the possible rows without using the solver's character table.
        for S in possible:
            if any((2*Q[i]+3*s-1)%37 for i,s in enumerate(S)):continue
            cols=[]
            for j in range(37):
                sites=list(range(j,111,37))
                if not any(all(111*x-37*sum(a)-3*S[i%3]+1==2*Q[i]
                               for i,x in zip(sites,a))
                           for a in product((-3,-1,1,3),repeat=3)):
                    cols.append(j)
            assert cols,('row left',z,Q,S)
            hits.append((k,S,cols))
            if verbose:print('Rows',S,'impossible columns',cols)
        count[k]+=1
    return count,sorted(hits)

def project(D,inputs):
    assert len(D['project'])==len(D['alternate'])==9
    assert sorted(D['entries'])==D['entries'] and len(D['entries'])==1612
    assert len(set(tuple(r[2])for r in D['entries']))==1612
    count,hits=last111(D['entries'],inputs,True)
    assert hits==[(8,(-5,-11,17),[35]),(8,(-3,-7,11),[0])]
    for k,(r,u,v)in enumerate(zip(D['project'],D['alternate'],counts(inputs))):
        assert r[:2]==u[:2]==[k,v]
        assert r[3:]==[count[k],0,0] and u[3:]==[0,0]
        assert 0<=r[3]<=r[2]<=v and 0<=u[2]<=v
    print('Order 111',sum(r[1]for r in D['project']),'patterns including zero,',
          sum(count.values()),'responses, no nonzero change allowed.')

def volume(g,k):
    c=[0,2,2,3][g]
    return sum(comb(c,i)*6**i*comb(36,j)*18**j*comb(36-j,h)*12**h
               for i in range(c+1)for j in range(5)for h in range(3)if i+2*j+3*h==k)

def signs(D):
    # Counts before shape and phase reductions, then the trace survivors.
    labels=[(g,k)for k in range(1,9)for g in range(4)]
    assert len(D['signs'])==len(D['trace'])==len(labels)
    allowed={(333**2-111*(111+8*m)-9*j+3*square(triple))//4
             for m in range(56)for j in range(9,586,8)for triple in row_sums()}
    assert (len(allowed),min(allowed),max(allowed))==(2301,11124,24948)
    hits=Counter()
    rejects=Counter()
    assert len(D['remaining'])==555
    for row in D['remaining']:
        g,k,t,*pairs=row
        assert (g,k)in labels and t in allowed
        hits[g,k]+=1
        proof=rectangles.terminal(row)
        if proof[0]=='row':
            assert proof==('row',0,2,1996)
            print('Second rectangle',row,proof)
        rejects[proof[0]]+=1
    for (g,k),s,t in zip(labels,D['signs'],D['trace']):
        assert s[:3]==t[:3]==[g,k,volume(g,k)] and s[3]==t[3]
        assert s[6:]==[0,0] and t[6:]==[hits[g,k]]
        for row in [s,t]:assert row[3]<=row[4]<=row[2] and row[6]<=row[5]<=row[4]
    assert rejects==Counter(difference=553,row=2)
    for name in ('signs','trace'):
        print(name,[sum(x)for x in list(zip(*D[name]))[2:]])
    print('Order 333',rejects)

def both(D):
    specs=list(joint.plans())
    left={(u[1],tuple(v))for u,v in specs}
    assert len(specs)==len(left)==66 and set(direct.cases())==left
    assert len(D['joint'])==66
    totals=[0,0,0,0,0]
    for j,((u,v),(s,w,a,b))in enumerate(zip(specs,D['joint'])):
        assert (s,w)==(u[1],v)
        ys=[c for c in range(-9,10,2)if (1-c-2*sum(w))%6==0]
        assert len(a)==len(b)==len(ys)
        for y,r,q in zip(ys,a,b):
            assert r[:2]==[j,y] and q[:2]==[s,y] and r[-2:]==q[-2:] and r[-1]==0
            assert all(t>=0 for t in r[2:]+q[2:])
            totals=[x+z for x,z in zip(totals,[1,*r[2:-1],q[2]])]
    assert totals==[214,49980142,40842311,4480747,70251176]
    print('Simultaneous test',totals)

def arithmetic():
    for p in (1999,3331,4663,6661,7993,10657,14653,15319,17317,21313,23977,25309,26641,30637):
        assert p%333==1 and all(p%j for j in range(2,isqrt(p)+1))
    for p,one,two in [(2,(16,1),(28,2)),(3,(14,0),(14,0)),
                      (17,(16,0),(16,0)),(409,(28,2),(16,1))]:
        for h,(r,k)in [(121,one),(232,two)]:
            assert (pow(p,r)*pow(h,k)-127)%(37 if p==3 else 333)==0 and r%2==0
    assert (127%9,127%37,pow(127,3,37),pow(127,9,333))==(1,16,26,1)
    assert 3264==2**6*3*17 and 3272==8*409
    assert pow(2,12,37)==26 and pow(2,24,37)==10
    assert {h for h in range(333)if h**3%333==1}=={1,10,100,112,121,211,223,232,322}
    # Check the worked example independently from the reconstruction.
    a=[-1,1,1,1,-1,1,-1]
    b=[1,-1,-1,1,-1,1,1]
    assert ac(a)==ac(b)==[7]+[-1]*6 and sum(a)==sum(b)==1
    u=[0,0,0,0,-1,0,-1]
    assert all(a[i]-2*u[i]==a[2*i%7]-2*u[2*i%7]for i in range(7))
    def values(x):
        return [sum(v*pow(7,i*j,29)for i,v in enumerate(x))%29 for j in [1,2,4,6,5,3]]
    assert values(u)==[10,6,14,27,13,19]
    assert [x*15%29 for x in values(a)]==[9,5,13,26,12,18]
    assert (4*(-4)*(14-8)*pow(14*(-4)-8*4,-1,29))%29==9

def run():
    D=read()
    arithmetic()
    inputs=margins(D)
    project(D,inputs)
    signs(D)
    both(D)
    return D,inputs

if __name__=='__main__':run()
