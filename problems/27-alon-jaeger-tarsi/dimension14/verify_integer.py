"""Check nonnegative integral split arrays satisfying the n=14 zero-full-support relaxation."""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json

def kraw(n,i,a):
    return sum((-1)**t*4**(i-t)*comb(a,t)*comb(n-a,i-t)
               for t in range(max(0,i-n+a),min(a,i)+1))

def check(path):
    data=json.loads(Path(path).read_text())
    n=14
    w,v=(data[k] for k in ('W','V'))
    for side,table in enumerate((w,v)):
        assert len(table)==n+1 and all(len(row)==n+1 for row in table)
        for i,row in enumerate(table):
            assert row[0]==int(i==0) and sum(row)==comb(n,i)*4**i
            for j,z in enumerate(row):
                assert type(z)==int and z>=0 and z==table[j][i]
                if i or j:assert z%4==0
                if i and j and ((side==0 and i+j<=6) or
                               (side==1 and (max(i,j)<=2 or sorted((i,j))==[1,3]))):
                    assert z==0
    assert w[n][n]==0
    for i,j in combinations_with_replacement(range(n+1),2):
        assert sum(kraw(n,i,a)*kraw(n,j,b)*w[a][b] for a in range(n+1) for b in range(n+1))==5**n*v[i][j]
    print('exact: W and V nonnegative, symmetric and integral with projective divisibility 4; all split identities and support conditions; W[14,14]=0')
if __name__=='__main__':
    check(Path(__file__).with_name('integer14.json'))

def check_individual_submatrix_ranks(path):
    """At each pair of subset sizes, exhibit exact rank counts separately."""
    n=14
    d=json.loads(Path(path).read_text())
    for r in range(n+1):
        for s in range(n+1):
            total=comb(n,r)*comb(n,s)
            maxrank=min(r,s)
            required=max(0,r+s-n)
            ks=[k for k in range(required,maxrank+1)
                if (s==k or s+n-r >= (7 if s-k==1 else s-k+7))
                and (r==k or r+n-s >= (5 if r-k==1 else r-k+5))]
            assert ks==list(range(min(ks),maxrank+1))
            def moment(table,a,b):
                return sum(comb(n-i,a-i)*comb(n-j,b-j)*table[i][j]
                           for i in range(a+1) for j in range(b+1))
            w=moment(d['W'],s,n-r); v=moment(d['V'],r,n-s)
            excess,remainder=divmod(w-total*5**(s-maxrank),4*5**(s-maxrank))
            assert not remainder and excess>=0
            counts={}
            for k in ks[:-1]:
                counts[k],excess=divmod(excess,(5**(maxrank-k)-1)//4)
            counts[maxrank]=total-sum(counts.values())
            assert excess==0 and min(counts.values())>=0
            assert sum(z*5**(s-k) for k,z in counts.items())==w
            assert sum(z*5**(r-k) for k,z in counts.items())==v
    print('All 225 rectangle sizes have separate integral rank distributions and satisfy both shortening moments.')

if __name__=='__main__':
    check_individual_submatrix_ranks(Path(__file__).with_name('integer14.json'))
