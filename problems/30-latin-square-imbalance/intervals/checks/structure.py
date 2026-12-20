"""Replay the window and cut tests on arbitrary Latin position tables."""
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
from random import Random
import re

from switches import latin


def small(n):
    def step(rows):
        if len(rows)==n:
            yield [list(row) for row in rows]
            return
        for row in permutations(range(n)):
            if all(all(x!=y for x,y in zip(row,s)) for s in rows):
                yield from step(rows+[row])
    yield from step([])


def imbalance(p):
    latin(p)
    n=len(p)
    target=n*(n+1)
    a=(target-2)//3
    assert n%3==1
    D=[[sum(abs(x-y) for x,y in zip(row,other)) for row in p] for other in p]
    for i,row in enumerate(D):
        assert row[i]==0 and not any(d%2 for d in row)
        assert sum(row)*3==n**3-n
    T=sum(abs(3*D[i][j]-target) for i,j in combinations(range(n),2))
    good=all(D[i][j] in (a,a+2) for i,j in combinations(range(n),2))
    assert 3*T>=4*n*(n-1)
    assert (3*T==4*n*(n-1))==good
    if good:
        assert all(row.count(a+2)==(n-1)//3 for row in D)
    return T,good,D


def shift_to_interval(v):
    y=sorted(v)
    delta=sorted(x-i for i,x in enumerate(y))
    return sum(abs(x-delta[len(y)//2]) for x in delta)


def partitions(p, T, rng):
    n=len(p)
    for b in range(2,n//2+1):
        if b>8 and n%b:
            continue
        for step in range(3):
            if step==0:
                order=sorted(range(n),key=lambda r:p[r][0])
            else:
                order=rng.sample(range(n),n)
            groups=[order[n*j//b:n*(j+1)//b] for j in range(b)]
            sizes=list(map(len,groups))
            disp=sorted(sum(shift_to_interval([p[i][s] for i in v]) for v in groups)
                        for s in range(n))
            E=sum(disp[:b])
            variance=b*sum(v*v for v in sizes)-n*n
            assert 2*T >= min(sizes)*(2*b*(b-1)*(n-b)-2*variance-b*(2*b*b+1)-12*E)
            if n%b==0:
                m=n//b
                for t in range(n+1):
                    E=sum(disp[:t])
                    lhs=(b-1)*(t*(m+1)-n)
                    assert T+6*(m-1)*E >= n*(m-1)*lhs
                    if 3*T==4*n*(n-1):
                        assert n*lhs<=2*n+6*E


def prefixes(p,rng):
    n=len(p)
    for _ in range(6):
        vals=[rng.randint(-10,10) for _ in range(n-1)]
        x=vals+[-sum(vals)]
        y=[rng.randint(-5,5) for _ in range(n)]
        path=[0]*(n+1)
        for i in range(n):
            for s,rank in enumerate(p[i]):
                path[rank+1]+=x[i]*y[s]
        for j in range(n):
            path[j+1]+=path[j]
        assert path[0]==path[n]==0
        C=(n-1)*(n+4)
        U=(sum(v*v for v in x)*sum(v*v for v in y))**3
        assert 16*max(map(abs,path))**6<=C*C*U
        assert (max(path)-min(path))**6<=C*C*U


def fits(n,h,c):
    m=n-h
    g=gcd(h,m)
    z=h*c%m
    return (h**3*(m*m+3*(2*c-m)**2)+2*m*(h*h+m*m-g*g)+12*h*z*(m-z)
            <=2*h*m*m*(n+1)+4*m*h*(h-1))


def subsquares():
    for n in range(2,46):
        for h in range(1,n//2+1):
            m=n-h
            for c in range(m+1):
                a=[max(0,min(h,j-c)) for j in range(n)]
                b=[j-v for j,v in enumerate(a)]
                energy=sum((m*x-h*y)**2 for x,y in zip(a,b))
                assert 6*m*energy==2*n*h*h*(c**3+(m-c)**3)+n*h*m*m
                x=h*c%m
                vals=[h*v%m for v in b]
                assert 6*sum(y*(m-y) for y in vals)==m*(m*m-gcd(h,m)**2)+6*h*x*(m-x)
    assert max(h for h in range(1,45) for c in range(89-h) if fits(88,h,c))==12
    assert max(h for h in range(1,45) if fits(88,h,0) or fits(88,h,88-h))==6
    assert min(e for e in range(89) if 88**6<=4*(87*92)**2*e**3)==13


def witnesses():
    src=Path(__file__).resolve().parents[2]/'lean'/'Witnesses.lean'
    src=src.read_text()
    data=re.findall(r'theorem order(\d+) : Attains \d+ := by\s+'
                    r'apply Cyclic.sound \(by decide\) \(unpack (0x[\da-f]+)\)',src)
    seq={int(n):list(int(v,16).to_bytes(int(n),'little')) for n,v in data}
    assert set(seq)==set(range(1,86,3))|{97}
    return seq


def main():
    rng=Random(1441)
    for n,expected in ((1,1),(4,288)):
        count=hits=0
        for p in small(n):
            T,good,D=imbalance(p)
            count+=1
            hits+=int(good)
            partitions(p,T,rng)
            if good:
                prefixes(p,rng)
        assert count==(1 if n==1 else 576)
        assert hits==expected
        print(n,count,"tables,",hits,"attaining",flush=True)
    for n,seq in witnesses().items():
        p=[seq[r:]+seq[:r] for r in range(n)]
        T,good,D=imbalance(p)
        assert good
        prefixes(p,rng)
        if n in (7,10,16,49,82,85,97):
            partitions(p,T,rng)
        if n==82:
            # The two outside switches of Abdul-Hadi, applied to ranks.
            q=[[1-v if v<=1 and r%2==0 else 161-v if v>=80 and r%41==0 else v
                for v in row] for r,row in enumerate(p)]
            assert q[1]!=q[0][1:]+q[0][:1]
            assert imbalance(q)==(T,True,D)
            partitions(q,T,rng)
            prefixes(q,rng)
    subsquares()
    print("30 archived witnesses, a noncirculant switch, partitions and subsquares passed")


if __name__=='__main__':
    main()
