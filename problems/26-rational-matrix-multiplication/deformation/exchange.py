"""Test all six-slot exchanges with five products of recombined factor spaces."""
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
from cross_slots import add,reduce_row,dyad
from laurent import load


def cover(pairs,targets,chosen=()):
    # All inputs are representatives modulo the blocks already selected.
    targets = [r for r in targets if r]
    if not targets:
        yield chosen
        return
    if len(chosen)==5:
        return
    candidates = {}
    for row in targets:
        for k in row:
            if k not in candidates:
                candidates[k] = [key for key,block in pairs.items() if any(k in v for v in block)]
    needed = min(candidates.values(),key=len)
    available = pairs.copy()
    for key in needed:
        block = available.pop(key)
        basis = {}
        for v in block:
            add(v,basis)
        remainder = {q:[x for v in b if (x:=reduce_row(v,basis))]
                     for q,b in available.items()}
        yield from cover({q:b for q,b in remainder.items() if b},
                       [reduce_row(v,basis) for v in targets],chosen+(key,))



def run(t, slots):
    outside = {}
    for r,(_,v,w) in enumerate(t,1):
        if r not in slots:
            for b,c in product(v.values(),w.values()):
                add(dyad(b,c),outside)
    pairs = {}
    for i,j in product(slots,repeat=2):
        basis = {}
        for b,c in product(t[i-1][1].values(),t[j-1][2].values()):
            add(reduce_row(dyad(b,c),outside),basis)
        pairs[i,j]=list(basis.values())
    # The (a,b) input slice of tr(ABC) is sum_c B[b,c] C[c,a].
    targets = [reduce_row({16*(4*b+c)+4*c+a:1 for c in range(4)},outside)
               for a,b in product(range(4),repeat=2)]
    all_pairs = {}
    for rows in pairs.values():
        for row in rows:
            add(row,all_pairs)
    assert all(not reduce_row(x,all_pairs) for x in targets)
    pooled = 0
    solutions = set()
    for left,right in product(slots,repeat=2):
        candidate = {key:block for key,block in pairs.items()
                     if key[0]!=left and key[1]!=right and key[0]!=key[1] and block}
        pool = {}
        for block in candidate.values():
            for v in block:
                add(v,pool)
        if any(reduce_row(x,pool) for x in targets):
            continue
        pooled += 1
        for hit in cover(candidate,targets):
            # Enumerate supersets and repetitions too. Even a zero projected
            # block can be used once the other blocks already span the target.
            allowed = [key for key in pairs if key[0]!=left and key[1]!=right and key[0]!=key[1]]
            for tail in combinations_with_replacement(allowed,5-len(hit)):
                solutions.add(tuple(sorted(hit+tail)))
    survivors = []
    for choice in sorted(solutions):
        multiplicity = Counter(choice)
        for key,allowed_count in multiplicity.items():
            basis = {}
            for key2 in multiplicity:
                if key2!=key:
                    for row in pairs[key2]:
                        add(row,basis)
            required = {}
            for v in targets:
                add(reduce_row(v,basis),required)
            if len(required)>allowed_count:
                break
        else:
            survivors.append(choice)
    return pooled,len(solutions),survivors


def main():
    from pair_locus import mod3, pack, short_circuits
    t = load()
    circuits = short_circuits([pack([mod3(x) for x in v[0][0]]) for v in t])
    masks = sorted({a|b for a,b in combinations(circuits,2) if (a|b).bit_count()==6})
    assert len(masks)==136
    pools = span_count = final_count = 0
    for mask in masks:
        slots = [i+1 for i in range(48) if mask>>i & 1]
        surviving,span_hits,choices = run(t,slots)
        pools += surviving
        span_count += span_hits
        final_count += len(choices)
        for choice in choices:
            print('Candidate',slots,choice,flush=True)
    print('Six-slot sets:',len(masks),'omission pairs:',36*len(masks))
    print('Pools requiring a five-block covering search:',pools)
    print('Distinct five-block multisets passing containment:',span_count)
    print('Passing all five omitted-block rank tests:',final_count)


if __name__=='__main__':
    main()
