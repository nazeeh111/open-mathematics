"""Alternative average test. The free entries belong directly to L."""
from fractions import Fraction
from pathlib import Path
import subprocess,tempfile
if not __debug__:raise RuntimeError("Enable assertions.")
N=37
P=[3,*range(5,19)]
def ac(f,d):return sum(v*f[(i+d)%37]for i,v in enumerate(f))
def derive():
    m=[]
    for i in (0,1,2,4):m.append([int(k==i)for k in range(37)]+[0])
    m.append([1]*38)
    for d in range(19):
        row=[0]*38
        for i,v in ((0,1),(1,1),(2,-1),(4,-1)):
            row[(i-d)%37]+=v
            row[(i+d)%37]+=v
        m.append(row)
    # Solve the linear equations, with entries 3 and 5 through 18 free.
    m=[[Fraction(v) for v in row]for row in m]
    ids=[i for i in range(37)if i not in P]
    for n,k in enumerate(ids):
        j=next(i for i in range(n,len(m))if m[i][k])
        m[j],m[n]=m[n],m[j]
        m[n]=[a/m[n][k]for a in m[n]]
        for j,h in enumerate(m):
            if j!=n:m[j]=[x-h[k]*y for x,y in zip(h,m[n])]
    assert not any(any(row) for row in m[len(ids):])
    mat=[]
    for j in range(37):
        if j in P:v=[0]+[int(i==j) for i in P]
        else:
            row=m[ids.index(j)]
            v=[row[-1]]+[-row[i]for i in P]
        assert all(int(5*x)==5*x for x in v)
        mat.append([int(5*x)for x in v])
    return mat

def probe():
    # A different family of test words. The lag totals of a valid partner
    # have nonnegative inner product with each of these autocorrelations.
    r=[1000,986,943,873,778,661,524,373,211,42,-127,-293,-451,-595,-722,-828,-912,-968,-996]
    a=r+r[:0:-1]
    f=[1,1,-1,0,-1]+[0]*32
    goal=[668*(k==0)-18-81*ac(f,k)for k in range(37)]
    for k in range(1,19):
        c=[ac(a,k*d%37)for d in range(37)]
        b=sum(x*y for x,y in zip(goal,c))
        assert b>0
        yield c,b
def directions():
    M=derive()
    tests=list(probe())
    B=2**62
    weights=[sum((B//v)*z[d]for z,v in tests)for d in range(37)]
    # All entries in M are five times their corresponding average.
    U=[[sum(weights[(k-j)%37]*M[j][i]for j in range(37))for i in range(16)]for k in range(37)]
    G=[[sum(M[k][i]*U[k][j]for k in range(37))for j in range(16)]for i in range(16)]
    den=1;scale=2**18
    cuts=[]
    for k in range(15,0,-1):
        assert G[k][k]>0
        A=[[scale*v//(den*B*25)for v in row]for row in G]
        assert 81*sum(abs(v)for row in A for v in row)<2**59
        # Rounding each entry down costs at most (1+9k)^2.
        cuts.append([18*scale+(1+9*k)**2]+[v for row in A for v in row])
        u=G[k][k]
        V=[[G[i][j]*u-G[i][k]*G[k][j]for j in range(k)]for i in range(k)]
        assert all(v%den==0 for row in V for v in row)
        G=[[v//den for v in row]for row in V]
        den=u
    return ''.join(' '.join(map(str,row))+'\n'for row in [*M,*cuts[::-1],*[[bound,*v[:19]]for v,bound in tests]])

def run():
    text=directions()
    with tempfile.TemporaryDirectory()as dest:
        src=Path(__file__).resolve().with_name("averages.cpp")
        exe=Path(dest)/"linear"
        subprocess.run(["c++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
        out=subprocess.run([str(exe)],input=text,text=True,check=True,stdout=subprocess.PIPE)
    M=derive()
    candidates=[]
    for line in out.stdout.splitlines():
        x=[1]+list(map(int,line.split()))
        assert len(x)==16
        d=[sum(u*v for u,v in zip(x,row))for row in M]
        assert all(k%5==0 and abs(k)<=45 for k in d)
        candidates.append(tuple(i//5 for i in d))
    print('Direct linear and probe conditions',len(candidates))
    return sorted(candidates)
if __name__=='__main__':
    from four import main
    from partners import check
    a=run()
    assert a==main()
    check(a)
    print('Every average independently confirmed')
