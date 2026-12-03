"""Identify every high-count normalized profile from an exported cut-chain run."""
from collections import Counter
from pathlib import Path
import runpy
import sys

here=Path(__file__).resolve().parent
decode=runpy.run_path(str(here/'rank-twelve-check.py'))['decode']
ids=range(8)

def canonical(rounds):
    inv={w:i for i,w in enumerate(rounds[0])}
    maps=[[inv[w] for w in p] for p in rounds]
    keys=[]
    for root in ids:
        queue=[root]
        for m in queue:
            for p in maps:
                if p[m] not in queue:queue.append(p[m])
        keys.append(tuple(tuple(queue.index(p[i]) for i in queue) for p in maps))
    return min(keys)

def cut_data(moves):
    sup=[];past=[];choices=[[] for _ in ids]
    for k,c in enumerate(moves):
        x=sum(1<<i for i in c)
        z=1<<k
        for j,y in enumerate(sup):
            if x&y:z|=past[j]
        past.append(z);sup.append(x)
        if len(c)==2:
            for i in c:choices[i].append(k)
    cuts=[]
    def build(left,selected,head):
        if not left:
            cuts.append(head);return
        m=(left&-left).bit_length()-1
        for k in choices[m]:
            if sup[k]&~left:continue
            if any(past[k]&(1<<j) or past[j]&(1<<k) for j in selected):continue
            build(left^sup[k],selected+[k],head|(past[k]^(1<<k)))
    build(255,[],0)
    cuts.sort(key=int.bit_count)
    ranks=[]
    for j,c in enumerate(cuts):
        ranks.append(max([0]+[ranks[i]+1 for i in range(j) if cuts[i]&~c==0]))
    return len(cuts),max(ranks)

if __name__=='__main__':
    known={}
    for line in (here/'latin-maximizers.txt').read_text().splitlines():
        f=line.split()
        if f[0]=='count':expected=int(f[1]);index=0
        if f[0]=='schedule':
            index+=1
            known[canonical([tuple(map(int,s)) for s in f[1:]])]=(expected,index)
    stats=Counter()
    total=0
    for line in Path(sys.argv[1]).read_text().splitlines():
        count,*codes=map(int,line.split())
        if count < (int(sys.argv[2]) if len(sys.argv)>2 else 268):continue
        total+=1
        moves=list(map(decode,codes))
        p=list(ids); men=[[i] for i in ids]; women=[[i] for i in ids]
        for c in moves:
            old=p.copy()
            for j,m in enumerate(c):
                w=old[c[(j+1)%len(c)]]
                assert w not in men[m];p[m]=w;men[m].append(w);women[w].append(m)
        saturated=all(len(r)==8 for r in men)
        complementary=saturated and all(men[m].index(w)==women[w].index(m) for m in ids for w in ids)
        key=known.get(canonical(list(zip(*men)))) if complementary else None
        cuts,rank=cut_data(moves)
        stats[count,saturated,complementary,key,cuts,rank]+=1
    for (count,s,c,key,cuts,rank),number in sorted(stats.items(),key=str):
        print('score',count,'saturated',int(s),'complementary',int(c),'class',key,'cuts',cuts,'rank',rank,'records',number)
    print('total',total)
