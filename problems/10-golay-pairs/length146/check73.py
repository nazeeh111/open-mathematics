"""Check CRT coordinates, native cubic ranks, full hits, and both orientations."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import subprocess
from crt73 import ORBITS,UNITS,K,P,fold_at,rotate,table, product, remainder, star, lift, parity_pairs
from even_factors import factors_squarefree
from folded_lift import folded


def independent_units():
    reps=[f for f in factors_squarefree((1<<73)-1) if f<star(f,10)]
    total=0
    for i in range(5):
        for sub in combinations(reps,i):
            m=1
            for f in sub:m=product(m,f)
            rhs=remainder(1<<36,m)
            piv={}
            for bit in range(36):
                v=remainder((1<<bit)|(1<<(72-bit)),m)
                while v and v.bit_length() in piv:v^=piv[v.bit_length()]
                if v:piv[v.bit_length()]=v
            while rhs and rhs.bit_length() in piv:rhs^=piv[rhs.bit_length()]
            if not rhs:total+=(-1)**i * 2**(36-len(piv))
    assert total==UNITS


def check(binary,tsv):
    independent_units()
    rows=table()
    rng=Random(146)
    controls={0,1,255,256,510,511,512,ORBITS-1,13193539758}
    controls.update(rng.randrange(ORBITS) for _ in range(128))
    summary=Counter()
    for index in sorted(controls):
        d,inv=fold_at(index,rows)
        e,ei=fold_at(-index,rows)
        assert rotate(inv,72)==e and rotate(ei,72)==d
        seed=d & ((1<<36)-1)
        assert folded(P,seed)==d
        res=lift(P,d)
        assert res is not None
        expected_fold=' '.join(map(str,('fold',seed,'affine' if res[0] else 'inconsistent',res[1])))
        expected={(seed,s,t) for s,t in parity_pairs(P,d)}
        if e!=d:expected.update((e&((1<<36)-1),s,t) for s,t in parity_pairs(P,e))
        output=subprocess.check_output([str(binary),str(tsv),str(index),str(index+1),'--trace','--emit'],text=True)
        assert expected_fold in output.splitlines()
        got=set()
        for line in output.splitlines():
            if line.startswith('solution '):
                _,k,s,t=line.split();got.add((int(k),int(s,16),int(t,16)))
        assert got==expected
        summary['controls']+=1
        summary['affine']+=int(res[0])
        summary['hits_with_swaps']+=len(got)
        if index==0:assert res[:2]==(True,4) and not expected
        if index==13193539758:assert len(got)==4
    print(dict(summary))


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('binary',type=Path)
    cli.add_argument('table',type=Path)
    a=cli.parse_args()
    check(a.binary.resolve(),a.table.resolve())
