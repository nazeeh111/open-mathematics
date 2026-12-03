"""Generate all systematic binary arrays and representatives for the parity search."""
from itertools import combinations, permutations, product
from functools import reduce
from operator import xor
from collections import Counter


def check_latin_squares():
    symbols=range(4)
    lines=list(permutations(symbols))
    squares=[sum(rows,()) for rows in product(lines,repeat=4)
             if all(len(set(col))==4 for col in zip(*rows))]
    eligible=set()
    count=0
    for f,g in combinations(squares,2):
        if len(set(zip(f,g)))==16:
            eligible.update((f,g))
            count+=1
    assert len(squares)==576 and len(eligible)==144
    for f in eligible:
        # Each coordinate function on four binary input bits is affine.
        assert all(f[x]==reduce(xor,(f[1<<i]^f[0] for i in range(4)
                                     if (x>>i)&1),f[0]) for x in range(16))
    return count


def generate():
    # Columns are four-bit covectors. The first two output pairs are systematic.
    bases=list(permutations((1,2,3),2))
    mixed_pairs=[(a+4*b,c+4*d) for (a,c),(b,d) in product(bases,repeat=2)]
    small=[s for s in range(1,256) if s.bit_count()<=4]
    masks=[]
    for p,q in product(mixed_pairs,repeat=2):
        if len({reduce(xor,t,0) for n in range(5) for t in combinations((*p,*q),n)})!=16:
            continue
        columns=(1,2,4,8,*p,*q)
        masks.append(frozenset(s for s in small if not reduce(xor,
                     (v for i,v in enumerate(columns) if (s>>i)&1),0)))
    assert len(masks)==len(set(masks))==432
    freq=Counter(s for m in masks for s in m)
    coordinates=sorted(freq,key=lambda s:(freq[s],s))
    assert len(coordinates)==96
    unseen=set(masks)
    representatives=[]
    for i,m in enumerate(masks):
        if m not in unseen:
            continue
        representatives.append(i)
        for perm in permutations(range(4)):
            for flips in product(range(2),repeat=4):
                targets=[2*perm[j//2]+((j%2)^flips[j//2]) for j in range(8)]
                image=frozenset(sum(((s>>j)&1)<<targets[j] for j in range(8)) for s in m)
                assert image in masks
                unseen.discard(image)
    assert len(representatives)==4 and not unseen
    return [sum((s in m)<<i for i,s in enumerate(coordinates)) for m in masks],representatives

if __name__=='__main__':
    assert check_latin_squares()>0
    masks,reps=generate()
    for m in masks:
        print(m>>64,m%(1<<64))
    print(*reps)
