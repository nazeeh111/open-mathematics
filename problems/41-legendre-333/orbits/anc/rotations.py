"""Check rotations of the nine signs and the individual multiplier test.

The two words to lift have different roles. Test rotating sign templates
on A. For B, impose only rotation of the *correlations* by 10.
"""
import argparse
from collections import Counter
from math import gcd
from data import energy,encode,decode,run,corr,project,where,trig
from projection import change,equal,read
import moments

if not __debug__:raise RuntimeError('Enable assertions.')


def inputs():
    (frame,),_=read('pairs')
    *_,b,a=frame
    equal(a,b)
    # A second normalized first array. The row reversal must reverse
    # the column index of A as well.
    a1=change(a,-1,1,-4)
    b1=change(b,1,0,4)
    equal(a1,b1)
    assert a!=list(a1)
    return a,a1,b


def group(x):
    c=[corr(x,h)for h in range(111)]
    actions=[]
    affine=[]
    for u in range(111):
        if gcd(u,111)>1:continue
        if all(c[i]==c[i*u%111]for i in range(111)):actions.append(u)
        for v in range(111):
            if all(x[i]==x[(u*i+v)%111]for i in range(111)):affine.append((u,v))
    assert affine==[(1,0),(10,0),(100,0)]
    probes=[2,11,29,3] if x[0]==1 else [21,95,43,11]
    remain=[(u,d)for u in range(111)for d in range(111)]
    counts=[]
    for i in probes:
        remain=[(u,d)for u,d in remain if x[i]==x[(u*i+d)%111]]
        counts.append(len(remain))
    assert remain==affine
    assert counts==([999,108,9,3] if x[0]==1 else [1998,222,27,3])
    print('Four probes',probes,'counts',counts,flush=True)
    assert actions==[1,10,11,100,101,110]
    test=[u for u in range(111)if gcd(u,111)==1]
    sizes=[]
    for i in (1,2,4):
        test=[u for u in test if (c[u*i%111]-c[i])%3==0]
        sizes.append(len(test))
    assert sizes==[36,24,6] and test==actions
    possible=[u for u in range(333) if u%111 in actions and u%9 in (1,8)]
    assert possible==[1,10,100,233,323,332]
    print('Lag symmetries modulo 3',sizes,'candidates',possible,flush=True)
    assert c[37]%3
    # Kernel of reduction modulo 111. The 74 nonfixed fibers have
    # three distinct points in a cycle and hence constant signs.
    assert sum(abs(y)==3 for y in x)<74
    assert all(len({i*u**j%333 for j in range(3)})==3
               for u in (112,223)for i in range(111)if i%3)
    for u in range(333):
        if u%111 not in (1,10,100) or u%9==1:continue
        assert {37*u**k%333 for k in range(3)}=={37,148,259}
    print('Triple sums at lag 37',c[37],'affine symmetries',affine,flush=True)


def slopes(x,n):
    assert len(x)==37*n
    def entry(r,j):
        return x[(37*r+(297 if n==9 else 75)*j)%(37*n)]
    for i in range(4):
        j=1<<i
        ok=tuple(k for k in range(n) if all(
            entry(t+h*k,j*pow(16,h,37))==entry(t,j)
            for h in range(1,9)for t in range(n)))
        assert ok
        yield ok


def verify_primary(lines,a,a1):
    pool=set()
    rows=Counter()
    for i,z in enumerate((a,a1)):
        line=next(lines)
        assert line=='parts %d 27 27 27 81 243 total 387420489'%i
        count=0
        for line in lines:
            if line.startswith('done '):break
            name,job,s=line.split()
            assert name=='candidate' and int(job)==i and s not in pool
            assert len(s)==333 and set(s)=={'+','-'}
            pool.add(s)
            y=[1 if c=='+'else -1 for c in s]
            assert project(y,111)==tuple(z) and all(slopes(y,9))
            h=energy(project(y,9))
            assert h>585
            count+=1
            rows[h]+=1
        assert line.split()[:4]==['done',str(i),'387420489','1809'] and count==1809
    assert not list(lines) and len(pool)==3618
    print('Rotating columns',len(pool),'minimum row energy',min(rows),
          'at that energy',rows[min(rows)],flush=True)


def verify_second(lines):
    assert list(lines)==['second %d 14348907 11978037 0'%i for i in range(2)]
    print('Minority indices',2*14348907,'after the row bound',2*11978037,
          'after the Fourier bound',0,flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true',help='Include both searches for rotating signs')
    opt=p.parse_args()
    a,a1,b=inputs()
    moments.check(a,b)
    for q in (a,b):group(q)
    for q in (a,a1):
        print('Projected rates',list(slopes(q,3)),flush=True)
        assert q[0]==q[37]==1 and abs(q[75*4%111])==1
        assert 0 not in list(slopes(q,3))[2]
    line=run('recovery',data=encode(b)+'\n').strip()
    assert line=='linear 36 48 12 systems 531440 consistent 0'
    print(line,flush=True)
    if opt.full:
        data=trig()+encode(a)+'\n'+encode(a1)+'\n'
        verify_primary(iter(run('rotations',data=data).splitlines()),a,a1)
        verify_second(run('check_rotations',data=data).splitlines())


if __name__=='__main__':main()
