"""Generate a kernel-checked row containment proof for a one-way comparison."""
from collections import defaultdict
from functools import cache

from verify import SEED, check


def assignments(rows,old):
    """Select a container for each row. The generator is outside the trust base."""
    plain=set(SEED[1]+SEED[2]+SEED[3])
    index=[]
    for col in zip(*old,strict=True):
        seen=defaultdict(int)
        for i,X in enumerate(col):
            for x in X:
                seen[x]|=1<<i
        index.append(seen)
    @cache
    def inside(f):
        return plain.issuperset(f)
    @cache
    def embed(f,g):
        if f==g:
            return 0
        where={x:i for i,x in enumerate(g)}
        check(len(g)<512,'index overflow')
        return sum(where[x]<<(9*i) for i,x in enumerate(f))
    for row in rows:
        pure=all(inside(f) for f in row)
        if pure:
            yield True,0,[0]*len(row)
        else:
            hits=-1
            for f,seen in zip(row,index,strict=True):
                hits &= seen[f[0]]
            check(hits.bit_count()==1,'missing or ambiguous original row')
            j=hits.bit_length()-1
            yield False,j,[embed(f,g) for f,g in zip(row,old[j],strict=True)]


def generate(gen,key,raw,donor):
    flags,parents,packed=zip(*assignments(donor,raw))
    n,m=len(raw),len(donor)
    k=int(key)
    a='Book'+key
    b=a+'alt'
    name='Direction'+key
    scope='Seven.D'+key
    out=gen.File(name,scope,['Cover',a,b])
    out('theorem solid : PureSeed pal := by unfold PureSeed; decide +kernel')
    out('def parent := '+gen.packed(parents))
    out('def ordinary (j : Nat) := '+gen.lit(gen.pack(flags,1))+'.testBit j')
    tests=['decide (parent j < '+str(n)+')']
    pieces=[]
    for i,col in enumerate(zip(*packed,strict=True)):
        # Store a small index per row. Most inclusions are identities.
        entries = list(dict.fromkeys(col))
        lookup = {z:r for r,z in enumerate(entries)}
        table = gen.table([gen.lit(x) for x in entries],index='i')
        if len(entries) == 1:
            table = f'if i == 0 then {table} else 0'
        out(f'def dictionary{i} (i : Nat) : Nat := '+table)
        tab=f'dictionary{i} ('+gen.packed([lookup[z] for z in col])+' j)'
        out(f'def emb{i} (j : Nat) : Nat := '+tab)
        lhs=f'{b}.c{i}.entry j'
        rhs=f'{a}.c{i}.entry (parent j)'
        check0=f'decide ({lhs} < {b}.lib.count)'
        test=f'coverTest pal (ordinary j) ({b}.fs ({lhs})) ({a}.fs ({rhs})) (emb{i} j)'
        tests.append(f'({check0} && {test})')
        path='h'+'.2'*(i+1)+('.1' if i+1<k else '')
        pieces.append(f'(cover_factor palette solid ({b}.good _ {path}.1) {path}.2)')
    test=tests.pop()
    for term in reversed(tests):
        test='('+term+' && '+test+')'
    out('def test (j : Nat) : Bool := '+test)
    gen.holds(out,'rows','test',m,64)
    out(f'''theorem result : Cross (out pal.side {a}.words) (inn pal.side {b}.words) := by
  apply covered_direction (s := {a}.row) (t := {b}.row) (n := {m}) (m := {n})
      (parent := parent) (flag := ordinary) palette {a}.result.valid
  intro j hj
  have h := from_zero rows j hj
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,{gen.cat(pieces,'cover_times')}⟩''')
    out.end()
    print('Cover',key,n,m,'ordinary',sum(flags),'subsets',m-sum(flags),flush=True)
