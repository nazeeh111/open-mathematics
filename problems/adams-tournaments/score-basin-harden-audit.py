"""Check all edges, modules, shortcut counts and nondecreasing components of the fixture."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

def examine(g,lines):
    n=len(g);changes={};weak=[set() for _ in g]
    for line in lines:
        if not line[0].isdigit():continue
        i,j,forward,reverse,d=map(int,line.split())
        assert d==forward-1-reverse
        for r in range(3):
            u=i//3*3+(i+r)%3;v=j//3*3+(j+r)%3
            assert g[u]>>v&1 and not g[v]>>u&1 and (u,v) not in changes
            changes[u,v]=d
            if d>=0:weak[u].add(v)
    assert len(changes)==n*(n-1)//2
    sources=sum(all(i not in s for s in weak) for i in range(n));sinks=sum(not s for s in weak)
    closure=[s|{i} for i,s in enumerate(weak)]
    for k in range(n):
        for i in range(n):
            if k in closure[i]:closure[i]|=closure[k]
    components={tuple(sorted(j for j in closure[i] if i in closure[j])) for i in range(n)}
    return changes,weak,sources,sinks,components

def separators(g,limit):
    n=len(g)
    rev=[sum(1<<u for u in range(n) if g[u]>>v&1) for v in range(n)]
    result=[]
    for k in range(limit+1):
        for cut in combinations(range(n),k):
            remaining=(1<<n)-1-sum(1<<v for v in cut)
            for orient in (g,rev):
                found=front=remaining&-remaining
                while front:
                    v=(front&-front).bit_length()-1;front^=1<<v
                    new=orient[v]&remaining&~found
                    found|=new;front|=new
                if found!=remaining:
                    result.append(cut);break
    return result

def main():
    import subprocess,sys
    folder=Path(__file__).resolve().parent
    if len(sys.argv)==3:
        hist=Counter()
        for line in Path(sys.argv[1]).read_text().splitlines():
            g=list(map(int,line.split()[1:]))
            data=subprocess.run([str(Path(sys.argv[2]).resolve())],input=line,text=True,
                                capture_output=True,check=True).stdout
            _,_,sources,sinks,components=examine(g,data.splitlines())
            hist[sources,sinks,max(map(len,components))]+=1
        for key,number in sorted(hist.items()):print(*key,number)
        return
    fixture=run_path(str(folder/'score-basin-harden-check.py'))
    g=fixture['g']
    assert separators(fixture['example'](1)[0],2)==[]
    cuts=separators(g,3);assert cuts==[(0,1,2)]
    print('one-middle remains strong after deleting at most two vertices')
    print('separators of size at most three in fixture',cuts)
    data=(folder/'score-basin-harden-all.txt').read_text().splitlines()
    changes,weak,sources,sinks,components=examine(g,data)
    n=len(g)
    shortcut=Counter((g[u]&~g[v]&~(1<<v)).bit_count() for u,v in changes)
    assert min(shortcut)>0
    for i in range(n):
        for j in range(i):
            s=(1<<i)|(1<<j)
            while True:
                new=sum(1<<a for a in range(n) if not(s>>a&1) and 0<(g[a]&s)<s)
                if not new:break
                s|=new
            assert s==(1<<n)-1
    print('minimum shortcuts',min(shortcut),'edges attaining it',shortcut[min(shortcut)])
    print('pairs generating the whole tournament as a module',len(changes))
    print('least change with edge',min((d,e) for e,d in changes.items()))
    print('W sources',[i for i in range(n) if all(i not in s for s in weak)])
    print('W sinks',[i for i,s in enumerate(weak) if not s])
    print('nontrivial W components',sorted(c for c in components if len(c)>1))
if __name__=='__main__':main()
