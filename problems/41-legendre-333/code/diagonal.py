"""Verify the arithmetic, coverage and grouped jobs in the diagonal cubic test."""
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path
from itertools import product
import json

from cubic_arithmetic import (J, ROOTS, ZERO, N, add, times, star, scale,
                              shift, flip, rotate, choices, factors, mass)
from cubic_jacobi import diagonal_prime
from quad_field import decomposition
if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='a8b4476e250a9fbe7ad51f75465c04becaca66ff0144c3f6cc7395daa0db1bf5'
PROGRAMS=['diagonal_cells','diagonal_cyclic']
CONTROLS=[
 [37,1,0,38,1,0,1,1,0,0,0,0,0,1,0,0,0,0,0],
 [37,1,0,38,0,-1,-1,1,0,0,0,0,0,1,0,0,0,0,0],
 [38,1370,-1,1,0,0,1,1,0,-37,0,0,0,1,0,-1,0,0,0],
 [36,0,0,37,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
]


def digest(b):return sha256(b).hexdigest()


def strengthen(row):
    w=[(p,k)for p,k in factors(row.q) if 10 not in decomposition(p,333)]
    if len(w)==1 and w[0][1]==1 and w[0][0] in (73,593,38629,140527):
        assert diagonal_prime(w[0][0],row.g)
        return row.enlarge(10)
    return row


def selection():
    output=[]
    initial=0
    for g in (1,-1):
        stats,pairs=choices(g)
        assert stats['kept']==(74 if g==1 else 21)
        for a,b in pairs:
            initial+=int(10 not in a.G and 10 not in b.G)
            options=[]
            for v in (strengthen(a),strengthen(b)):
                possible=v.possibilities()
                if not possible:break
                if 10 not in v.G:continue
                trials=[]
                for w,centers in possible:
                    assert len(centers)==1
                    u=[v.M,v.L,v.h[0],v.t,*v.W,g,*sum(w,()),*sum(centers[0],())]
                    trials.append(u)
                m=(v.M-mass(possible[0][1][0]))//3
                r=(v.t+sum(v.W))%3
                # The score only determines which side to disprove.
                score=len(trials)*3**max(m-20,0)
                if r or sum(v.W)%3:score*=1000
                options.append((score,trials))
            else:
                assert options
                output.append(min(options)[1])
    assert initial==7 and len(output)==88
    rows=sorted(r for group in output for r in group)
    assert len(rows)==161
    return rows


def triple(t):
    return tuple(tuple(t[i:i+2]) for i in (0,2,4))


def normalize(row):
    M,L,h,t,a,b,g,*v=row
    u,c=triple(v[:6]),triple(v[6:])
    images=[]
    for _ in range(2):
        for k in range(9):
            images.append((c,u))
            c,u=shift(c),shift(u)
        c,u=flip(c),flip(u)
    c,u=min(images)
    if (a+b)%3:
        while b%3:a,b=rotate((a,b))
    key=(M,L,h,t,(a+b)%3,b%3,g if (a+b)%3 else 1,*sum(u,()),*sum(c,()))
    return key,(a,b,g)


@cache
def jobs():
    groups={}
    for i,row in enumerate(selection()):
        key,amp=normalize(row)
        groups.setdefault(key,(i,set()))[1].add(amp)
    assert len(groups)==59 and sum(len(v)for i,v in groups.values())==91
    out={i:([*k[:4],*min(v),*k[7:]],sorted(v)) for k,(i,v) in groups.items()}
    for j,w in enumerate(CONTROLS):out[-1-j]=(w,[tuple(w[4:7])])
    return out


def parameters(i):
    row,amp=jobs()[i]
    return (' '.join(map(str,[i,*row,len(amp),*sum(amp,())]))+'\n').encode()


def positive(i,mode,line):
    params=CONTROLS[-1-i]
    M,L,h,t,a,b,g,*v=params
    c=triple(v[6:])
    command,l,*body=line.split()
    assert command=='hit' and int(l)==i
    if not mode:
        assert len(body)==1 and len(body[0])==39
        def entry(j):
            n=int(body[0][j])-3
            assert abs(n)<=3
            if not n:return ZERO
            return scale(ROOTS[abs(n)-1],1 if n>0 else -1)
        z=[entry(j)for j in range(39)]
        assert tuple(z[-3:])==c
        label={j:k%12 for j,k in J.items()}
    else:
        plus,minus,r,s=map(int,body)
        assert not plus&minus and not r&s
        z=[]
        for j in range(36):
            u=((plus>>j)&1)-((minus>>j)&1)
            z.append(scale(ROOTS[(((r>>j)&1)-((s>>j)&1))%3],u))
        z.extend(c)
        label={}
        for j in range(1,37):
            if j in label:continue
            k=len(label)//3
            for u in (1,10,26):label[j*u%37]=k
    rows=[[z[36+p],*[z[12*p+label[j]]for j in range(1,37)]]for p in range(3)]
    assert sum(map(mass,rows))==M
    assert tuple(tuple(map(sum,zip(*v)))for v in rows)==triple(params[7:13])
    for d,s in product(range(37),range(2)):
        val=ZERO
        for j,p in product(range(37),range(3)):
            u=times(star(rows[p][j]),rows[(p+s)%3][(j+d)%37])
            if p+s==3:u=times(ROOTS[2],u)
            val=add(val,u)
        want=(M if d==0 else M-t,0)
        if s:
            want=(h,0)
            if d:want=add(want,times((a,b),ROOTS[g*J[d]%3]))
        assert val==want
    # A hit represents the distinct images of its residue mask. In a
    # stabilizer, every assignment on the same mask is already printed.
    return {tuple(row[(m*j)%37] for row in rows for j in range(37))
            for m in (1,8,64,512)}


def check(i,x):
    words=x[0].split()
    assert words[0]=='done' and x[1]==digest(parameters(i))
    j,m,r,w,n,k,l,d,o,count,actual,final,hits=map(int,words[1:])
    row,amps=jobs()[i]
    M,L,h,t,a,b,g,*v=row
    assert i==j and 3*m==M-mass(triple(v[6:]))
    assert (r,w)==((t+a+b)%3,(a+b)%3)
    size=(20412 if r else 756 if w else 729)
    assert size**2>=n>=k==l>=o>=0
    assert 0<=d<=m and o<=count==actual<=o*3**d
    assert count>=final>=hits>=0 and (hits>0)==(i<0)
    if i<0:
        assert len(x)==4
        solutions=[]
        for mode,lines in enumerate(x[2:]):
            expanded=set()
            for y in lines:expanded.update(positive(i,mode,y))
            assert len(expanded)==hits
            solutions.append(expanded)
        assert solutions[0]==solutions[1]
    else:assert len(x)==2
    return n,k,o,count,final,hits


def verify(cache_dir=None):
    data=(E/'diagonal.json').read_bytes()
    assert digest(data)==BOOK
    saved={int(i):x for i,x in json.loads(data).items()}
    assert set(saved)==set(jobs())
    totals=[]
    for j in sorted(saved):
        record=saved[j]
        row=check(j,record)
        if j>=0:totals.append(row)
        if cache_dir is not None:
            f=cache_dir.folder/f'diagonal-{j}.in'
            f.write_bytes(parameters(j))
            for k,name in enumerate(PROGRAMS):
                words=record[2+k]if j<0 else []
                out=('\n'.join(words+[record[0]])+'\n').encode()
                cache_dir.job(name+'-'+str(j),[cache_dir.compile(name)],stdin=f,out=out,err=None)
    print('Diagonal cubic fields',len(totals),list(map(sum,zip(*totals))))


if __name__=='__main__':verify()
