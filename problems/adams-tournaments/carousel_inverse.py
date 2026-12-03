"""Check the explicit flipped-minor formula in switched transitive tournaments."""
from fractions import Fraction
from itertools import groupby, product
from carousel_minors import rows_for, weight


def inverse_rows(word):
    groups=[list(group) for _,group in groupby(range(len(word)),key=word.__getitem__)]
    if len(groups)%2==0:
        groups[0]=groups.pop()+groups[0]
    q=len(groups)
    d=q//2
    if d==0:
        return None
    chains=[None]*q
    for t,vertices in enumerate(groups):
        chains[(t*pow(2,-1,q))%q]=vertices
    n=len(word)
    m=[[Fraction(0)]*n for _ in word]
    for i,chain in enumerate(chains):
        for j,v in enumerate(chain):
            m[v][v]-=1
            if j:
                m[v][chain[j-1]]+=1
            else:
                for other in chains:
                    m[v][other[-1]]+=Fraction(1,d)
                m[v][chains[(i+d)%q][-1]]-=1
    return d,m


def main():
    checks=0
    for n in range(2,9):
        for word in product((0,1),repeat=n):
            rows=rows_for(word)
            all_vertices=(1<<n)-1
            base=weight(rows,all_vertices)
            data=inverse_rows(word)
            for u,row in enumerate(rows):
                for v in range(n):
                    if not (row>>v)&1:
                        continue
                    if data is None:
                        delta=int(n>=3 and row.bit_count()==n-1 and rows[v]==0)
                    else:
                        d,m=data
                        delta=d*(m[u][v]-m[v][u]+m[u][u]*m[v][v]-m[u][v]*m[v][u])
                    changed=rows.copy()
                    changed[u]^=1<<v
                    changed[v]^=1<<u
                    assert weight(changed,all_vertices)-base==delta
                    checks+=1
    print("flipped signed minors checked",checks)

if __name__=='__main__':
    main()
