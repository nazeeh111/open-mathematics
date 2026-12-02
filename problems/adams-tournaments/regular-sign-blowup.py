"""Check all cross-arc changes in minimal balanced substitutions of small quotients."""
from math import prod
from pathlib import Path
from runpy import run_path

folder=Path(__file__).resolve().parent
profiles=run_path(str(folder/'min-pivot-search-cert.py'))['endpoint_profiles']

def aggregate(rows,weights,h):
    n=len(rows);multipliers=[1]
    for w in weights:multipliers.append(multipliers[-1]*(w+1))
    bound=multipliers[-1]
    visits=[tuple((i//s)%(w+1) for s,w in zip(multipliers,weights)) for i in range(bound)]
    factors=[prod(h[j][r] for j,r in enumerate(rs)) for rs in visits]
    predecessor=[[v for v,g in enumerate(rows) if g>>u&1] for u in range(n)]
    p=[]
    for start in range(n):
        totals=[0]*n
        dp=[[0]*n for _ in visits]
        dp[multipliers[start]][start]=1
        for mask,r in enumerate(visits):
            if not r[start]:continue
            for end,k in enumerate(r):
                if not k:continue
                prev=dp[mask-multipliers[end]]
                val=dp[mask][end]+sum(prev[u] for u in predecessor[end])
                dp[mask][end]=val;totals[end]+=factors[mask]*val
        p.append(totals)
    return p

def main():
    hs={}
    for w in (1,3,5,7,9):
        g=[sum(1<<((i+d)%w) for d in range(1,w//2+1))for i in range(w)]
        hs[w]=profiles(g)[0]
    for line in (folder/'regular-sign-bases.txt').read_text().splitlines():
        first,second=line.split(' rows');n,*w=map(int,first.split());g=list(map(int,second.split()))
        p=aggregate(g,w,[hs[b] for b in w])
        changes=[]
        for i in range(n):
            for j in range(n):
                if g[i]>>j&1:
                    num=p[i][j]-p[j][i]
                    assert num%(w[i]*w[j])==0
                    changes.append(num//(w[i]*w[j])-1)
        print(n,sum(w),max(changes),sum(d>=0 for d in changes),flush=True)
if __name__=='__main__':main()
