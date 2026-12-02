"""Expand reversal orbits and audit modules and nondecreasing-arc components."""
from pathlib import Path

def audit(path):
    lines=path.read_text().splitlines()
    base=int(lines[0].split()[1]);g=list(map(int,lines[1].split()[1:]))
    n=len(g);changes={}
    for line in lines[2:-1]:
        i,j,after,delta=map(int,line.split())
        assert after-base==delta
        for l in range(3):
            a=3*(i//3)+(i%3+l)%3;b=3*(j//3)+(j%3+l)%3
            assert g[a]>>b&1 and (a,b) not in changes
            changes[a,b]=delta
    assert len(changes)==n*(n-1)//2
    w=[1<<i for i in range(n)]
    for (i,j),d in changes.items():
        if d>=0:w[i]|=1<<j
    print('W sources',[j for j in range(n) if not any(d>=0 and v==j for (u,v),d in changes.items())])
    print('W sinks',[i for i in range(n) if not any(d>=0 and u==i for (u,v),d in changes.items())])
    for k in range(n):
        for i in range(n):
            if w[i]>>k&1:w[i]|=w[k]
    components={tuple(j for j in range(n) if (w[i]>>j)&(w[j]>>i)&1) for i in range(n)}
    print('W components',sorted(components))
    modules=[]
    for s in range(1,(1<<n)-1):
        if s&(s-1) and all(s>>i&1 or (g[i]&s) in (0,s) for i in range(n)):
            modules.append(s)
    print('nontrivial proper module masks',modules)
    print('decreasing representatives (one per rotation orbit)')
    for (i,j),d in sorted(changes.items()):
        if i%3==0 and d<0:print(i,j,d)
if __name__=='__main__':
    audit(Path(__file__).with_name('score-basin-W.txt'))
