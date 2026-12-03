"""Compressed two-site errors for the 60-entry AME(4,6) in ring_search.cpp."""
from itertools import permutations, product
from collections import Counter
from pathlib import Path
import re
import numpy as np

P = 97
SQRT2 = next(i for i in range(P) if i*i % P == 2)
ZETA = next(i for i in range(2, P) if pow(i,3,P)==P-1 and pow(i,2,P)!=1)

def tensor():
    table = Path(__file__).with_name("ring_search.cpp").read_text().split(
        'const char* officers[]={',1)[1].split('};',1)[0]
    v = np.zeros((6,6,6,6),dtype=np.int64)
    for k, cell in enumerate(re.findall(r'"([^"]+)"',table)):
        for sign,a,b in re.findall(r'([+*-])(\d)(\d)',cell):
            v[(*divmod(k,6),int(a),int(b))] = {'*':SQRT2,'+':1,'-':-1}[sign]
    assert np.count_nonzero(v)==60
    return v

def rank(m):
    m=m.copy()%P
    k=0
    for j in range(m.shape[1]):
        nz=np.flatnonzero(m[k:,j])
        if not len(nz):continue
        a=k+int(nz[0])
        m[[k,a]]=m[[a,k]]
        coeff=(m[k+1:,j]*pow(int(m[k,j]),-1,P))%P
        m[k+1:,j:]=(m[k+1:,j:]-coeff[:,None]*m[k,j:])%P
        k+=1
    return k

def maps(v,delta):
    x,z=delta
    left=np.roll(v,-x,axis=1)*np.array([pow(ZETA,z*r,P) for r in range(6)])[None,:,None,None]
    return np.einsum('lrit,mrjt->ijlm',left,v).reshape(36,36)

def main():
    v=tensor()
    data={}
    for l,a,b,c in permutations(range(4)):
        t=v.transpose(l,a,b,c)
        for d in product(range(6),repeat=2):
            if d!=(0,0):
                data[l,a,b,d]=rank(maps(t,d))
    for l,a in permutations(range(4),2):
        ds=[max(data[l,a,b,d] for b in range(4) if b not in (l,a))
            for d in product(range(6),repeat=2) if d!=(0,0)]
        assert min(ds) >= 17 and sum(r >= 22 for r in ds) >= 34
        print(l,a, sorted(Counter(ds).items()))

def reindexings():
    # Affine changes n -> ±n+c normalize the set of cyclic Weyls.
    return [p for p in permutations(range(6))
            if p == min(tuple(p[(s*k+c)%6] for k in range(6))
                        for s in (-1,1) for c in range(6))]

def check_reindexings():
    v=tensor()
    relabel=reindexings()
    assert len(relabel)==60
    # Inversion covers x=4,5 since adjoint preserves each image dimension.
    for l,a in permutations(range(4),2):
        b,c = [i for i in range(4) if i not in (l,a)]
        for p in relabel:
            t=v.transpose(l,a,b,c)[:,list(p),:,:]
            for d in product((1,2,3),range(6)):
                assert max(rank(maps(t,d)),rank(maps(t.swapaxes(2,3),d))) >= 19
        print("Relabelled:",l,a,"all 60 representatives pass",flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--relabel", action="store_true")
    if parser.parse_args().relabel:
        check_reindexings()
    else:
        main()
