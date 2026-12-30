"""Check the five signed support classes in the small-weight calculation."""
import argparse,subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from defects import CASES,Model,table,E,H,G,GG
import lift
if not __debug__:raise RuntimeError('Enable assertions.')
ROOT=Path(__file__).resolve().parent

def digest(s):return sha256(s).hexdigest()
def digits(v,n):
    assert 0<=v<3**n
    return [v//3**j%3 for j in range(n)]
def support_check(exe,cache):
    # Verify each label, and that each exceptional support size has
    # exactly two signed directions. The signs are both tested.
    for j,pair in enumerate(lift.words()):
        P=lift.Problem(pair)
        _,_,_,_,_,rows=next(lift.polynomials(P))
        spec=lift.distribution(P,rows,exe.parent,cache)
        retain={(a,b):r for (a,b),r in spec.items()
                 if 2*a+b<9 or a+b<7 or (a==0 and b<10)}
        assert all(v==2 for v in retain.values())
        for i,s in CASES:
            if i!=j:continue
            u=sum(abs(r)<=P.n for r in s)
            assert retain.pop((u,len(s)-u))==2
            m=Model(i,s)
            assert any(m.S) and len(m.S)==P.m
            # The sum of the three rotated linear equations must vanish.
            z=m.signs(m.zero,m.zero,*m.mid[0])
            from defects import L
            assert all((a+b+c)%3==0 for a,b,c in zip(L(z,H),L(z,G),L(z,GG)))
        assert not retain

def run(root,cache,workers,emit=None):
    exe=lift.compile_one(root,'cubics')
    lift.compile_one(root,'weights')
    support_check(exe,cache)
    if cache:cache=cache/'cubics';cache.mkdir(exist_ok=True)
    stamp=(ROOT/'cubics.cpp').read_bytes()
    counts=[]
    for j,case in enumerate(CASES):
        model=Model(*case)
        raw=table(model)
        token=digest(stamp+raw)
        def one(a):
            b=a+3**16
            key=digest(str((token,a,b)).encode())
            f=cache/f'{j}-{a}.txt' if cache else None
            if f and f.exists():
                meta,x=f.read_bytes().split(b'\n',1)
                assert meta.split()[0].decode()==key+digest(x)
            else:
                z=subprocess.run([exe,str(a),str(b)],input=raw,capture_output=True,check=True)
                x=z.stdout
                if f:
                    tmp=f.with_suffix('.new')
                    tmp.write_bytes((key+digest(x)).encode()+b' '+z.stderr.strip()+b'\n'+x)
                    tmp.replace(f)
            *hits,last=x.decode().splitlines()
            assert last==f'done {a} {b} {b-a} {len(hits)}'
            assert len(set(hits))==len(hits)
            for row in hits:
                h,k,l=map(int,row.split())
                assert a<=h<b and 0<=k<4 and 0<=l<3**model.k
            return hits
        seen=0
        first=Counter()
        with ThreadPoolExecutor(max_workers=workers)as pool:
            for rows in pool.map(one,range(0,3**model.n,3**16)):
                for row in rows:
                    h,k,l=map(int,row.split())
                    err,v=model.lift(digits(h,model.n),k,digits(l,model.k),True)
                    assert not any(err)
                    r=E(v,H)
                    assert any(r)
                    first[H[next(i for i,t in enumerate(r)if t)]]+=1
                    if emit:emit('defect'+str(j),v)
                    seen+=1
        print(j,'arguments',3**model.n,'roots',seen,'first failure',sorted(first.items()),flush=True)
        counts.append(seen)
    assert counts==[320,2986,2967,341,327]
    return counts
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path)
    p.add_argument('--workers',type=int,default=1)
    a=p.parse_args()
    if a.cache:a.cache.mkdir(exist_ok=True,parents=True)
    assert a.workers>0
    with TemporaryDirectory()as b:run(Path(b),a.cache,a.workers)
if __name__=='__main__':main()
