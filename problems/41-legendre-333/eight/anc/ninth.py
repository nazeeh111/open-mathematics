"""Check the short exceptional profile and the flattened list of eight sites."""
from collections import Counter
from itertools import permutations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess
import margins
if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent


def words():
    for e in (1,-1):
        x=(-1,e,1,-1,-e,1,-1,0,1)
        for a,b in ((-2,4),(4,-2)):
            for u,v in ((-12,-2),(-2,-12)):
                yield x,(a,u,b,a,v,b,a,9,b)


def check():
    with TemporaryDirectory()as d:
        exe=Path(d)/'nine'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(HERE/'nine.cpp'),
                        '-o',str(exe)],check=True)
        info,*lines=subprocess.check_output([str(exe)],text=True).splitlines()
    assert info=='totals 17 words 3402 pairs 229392 close 144 ordered 24 missing 7 8'
    assert len(lines)==8 and set(tuple(map(int,s.split()))for s in lines)=={x+y for x,y in words()}
    for x,y in words():
        assert sum(x)==0 and sum(y)==1
        assert all((r+s)%2 for r,s in zip(x,y))
        assert [g+h for g,h in zip(margins.ac(x),margins.ac(y))]==[297]+[-37]*8
        powers=[]
        for e in (-1,1):
            a=[s+e*r for r,s in zip(x,y)]
            c=margins.ac(a)
            assert c[1]==c[2]==c[4]
            powers.append((c[0]+2*c[3]-3*c[1],c[0]-c[3]))
        assert sorted(u for u,v in powers)==[172,496]
        assert sorted(v for u,v in powers)==[304,364]
    print(info)


def classes():
    # Positions in rows 1 and 4 have opposite signs. All other
    # occupied rows in each residue class mod 3 have the same sign.
    for i,p,m,k,h in margins.prescribed_codes():
        seen=set();counts=Counter()
        for a,b,l in product(set(permutations(p[:4])),set(permutations(p[4:])),(1,4)):
            u=tuple(sorted((37*r+297*j)%333 for r,j in zip((2,5,8,l),a)))
            w=tuple(sorted((37*r+297*j)%333 for r,j in zip((0,3,6,5-l),b)))
            assert len({j%9 for j in u+w})==8 and all(j%9!=7 for j in u+w)
            assert sorted(j%37 for j in u)==sorted(p[:4])
            assert sorted(j%37 for j in w)==sorted(p[4:])
            assert (u,w)not in seen
            seen.add((u,w))
            terms=Counter(j%111 for j in u)
            terms.subtract(j%111 for j in w)
            short=tuple(sorted(terms.items()))
            assert sum(abs(v)for j,v in short)==8
            counts[short]+=1
        # Alternative construction. Choose the two sites in row class
        # 1, then all remaining row classes are forced.
        expected=set()
        for x,y in product(p[:4],p[4:]):
            v=Counter()
            for a,j in ((p[:4],x),(p[4:],y)):
                side=list(a)
                side.remove(j)
                s=1 if j==x else -1
                v[(37+75*j)%111]+=s
                for z in side:v[(37*(2 if s==1 else 0)+75*z)%111]+=s
            expected.add(tuple(sorted(v.items())))
        assert counts.keys()==expected
        for v,multiplicity in sorted(counts.items()):
            yield i,v,multiplicity


if __name__=='__main__':
    check()
    table=list(classes())
    assert len(table)==184 and sum(k for _,_,k in table)==10560
    print('Eight-site supports with signs',10560,'and distinct projections',184)
