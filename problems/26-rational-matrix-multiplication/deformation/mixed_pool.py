"""Rank certificates for generic mixtures of rational paired-product dictionaries."""
from itertools import product
from pathlib import Path
from random import Random
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from flips import load, rank_mod
from factor_dictionary import matrix_rank, probe, projective_signed_vectors
from verify import verify

PRIME=101
SEEDS=('baseline48.json','alternative/cloudroom-shear-2.json')


def transpose(a):
    return list(map(list,zip(*a)))


def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col))%PRIME for col in zip(*b)] for row in a]


def reshape(v):
    return [list(v[i:i+4]) for i in range(0,16,4)]


def inverse(a):
    rows=[r.copy()+[int(i==j) for j in range(4)] for i,r in enumerate(a)]
    for k in range(4):
        j=next((j for j in range(k,4) if rows[j][k]%PRIME),None)
        if j is None:
            return None
        rows[k],rows[j]=rows[j],rows[k]
        rows[k]=[x*pow(rows[k][k],-1,PRIME)%PRIME for x in rows[k]]
        for j in range(4):
            if j!=k:
                rows[j]=[(x-rows[j][k]*y)%PRIME for x,y in zip(rows[j],rows[k])]
    return [row[4:] for row in rows]


def gauge(rng):
    while True:
        a=[[rng.randrange(PRIME) for _ in range(4)] for _ in range(4)]
        inv=inverse(a)
        if inv is not None:
            return a,inv


def transformed_pairs(data,g):
    (x,_),(_,yi)=g[:2]
    y=g[1][0]
    zi=g[2][1]
    rows=[]
    for (a,b,c),_ in data:
        u=sum(matmul(matmul(transpose(x),reshape(a)),transpose(yi)),[])
        v=sum(matmul(matmul(transpose(y),reshape(b)),transpose(zi)),[])
        rows.append([i*j%PRIME for i in u for j in v])
    return rows


def bases(forms):
    rng=Random(206)
    ids=list(range(48))
    rng.shuffle(ids)
    groups=[ids[i:i+16] for i in (0,16,32)]
    def rank(g):
        return rank_mod([forms[i] for i in g],PRIME)
    ranks=list(map(rank,groups))
    for _ in range(50000):
        if sum(ranks)==48:
            return groups
        a,b=rng.sample(range(3),2)
        i,j=rng.randrange(16),rng.randrange(16)
        groups[a][i],groups[b][j]=groups[b][j],groups[a][i]
        ra,rb=rank(groups[a]),rank(groups[b])
        if ra+rb>=ranks[a]+ranks[b]:
            ranks[a],ranks[b]=ra,rb
        else:
            groups[a][i],groups[b][j]=groups[b][j],groups[a][i]
    raise AssertionError('no partition found')


def main():
    data=[load(ROOT/path) for path in SEEDS]
    for path,terms in zip(SEEDS,data):
        verify(ROOT/path,48)
        for group in bases([f[2] for f,_ in terms]):
            print(path,'output basis',*(i+1 for i in sorted(group)))
    forms=[[f[0] for f,_ in terms] for terms in data]
    both=sorted(set(forms[0]+forms[1]))
    probes=[(p,q) for p,q in product(projective_signed_vectors(),repeat=2)
            if len(probe(p,q,forms[0]))==4]
    assert len(both)==52 and len(probes)==8
    assert all(matrix_rank(u)+sum(bool(probe(p,q,[u])) for p,q in probes)==2 for u in both)
    print('Untransformed union: 52 first forms all have rank plus probe count two.')
    rng=Random(20261203)
    placements=[[gauge(rng) for _ in range(3)] for _ in range(7)]
    candidates=[[transformed_pairs(t,g) for t in data] for g in placements]
    for n in range(8):
        rows=[row for j,seeds in enumerate(candidates) for row in seeds[int(j<n)]]
        dimension=rank_mod(rows,PRIME)
        print('Shear copies:',n,'combined paired span rank:',dimension,flush=True)
        assert dimension==240


if __name__=='__main__':
    main()
