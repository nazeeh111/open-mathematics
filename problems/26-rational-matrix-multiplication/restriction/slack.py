"""Term-vanishing bound for arbitrary B,C embeddings preserving the product."""
from collections import defaultdict
from itertools import combinations,product
from pathlib import Path
import sys

from project import basis,load,matrices,dot,perp,eye
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flips import normalize
from local_rank import pack,plus,rank


def sparse_relations(forms):
    # Every relation of weight <=5 is a disjoint equality of signed sums of
    # sizes <=2 and <=3. Over F3 the only nonzero coefficients are signs.
    seen = defaultdict(set)
    relations = set()
    for k in range(4):
        for ids in combinations(range(len(forms)),k):
            mask = sum(1<<i for i in ids)
            for signs in product((1,-1),repeat=k):
                value = (0,0)
                for i,sign in zip(ids,signs):
                    value = plus(value,forms[i][::sign])
                for m in seen[value] if value in seen else ():
                    if m&mask==0 and m!=mask:
                        relations.add(m|mask)
                if k<=2:
                    seen[value].add(mask)
    return relations


def large_flats(forms):
    packed = [pack(normalize(row)[1]) for row in forms]
    assert rank(packed)>=4 and all(any(v) for v in packed)
    n = len(forms)
    extra = defaultdict(int)
    for mask in sparse_relations(packed):
        ids = [i for i in range(n) if mask>>i&1]
        others = [i for i in range(n) if not mask>>i&1]
        for j in ids:
            initial = mask^(1<<j)
            for more in combinations(others,5-len(ids)):
                key = initial | sum(1<<i for i in more)
                extra[key] |= 1<<j
    regions = set()
    for key,added in extra.items():
        # With dependent key the same relation can spuriously involve an extra
        # slot through a nonminimal circuit. Keep independent bases only.
        if rank(packed[i] for i in range(n) if key>>i&1)==4:
            regions.add(key|added)
    return regions


def transpose(v,n):
    return [x for col in zip(*(v[i:i+n] for i in range(0,len(v),n))) for x in col]


def oriented(terms, side):
    if not side:
        return terms
    return [[transpose(a,4),transpose(c,4),transpose(b,5)] for a,b,c in terms]


def selected(mask):
    return [i for i in range(mask.bit_length()) if mask>>i&1]


def witness(terms,h,slots):
    left = perp((h,),5)
    gram = [[dot(a,b) for b in left] for a in left]
    inverse = [row[4:] for row in basis([row+list(unit) for row,unit in zip(gram,eye(4))])]
    right = [[dot(col,x) for x in zip(*left)] for col in zip(*inverse)]
    assert [[dot(a,b) for b in right] for a in left]==[list(x) for x in eye(4)]
    v,wt = matrices(terms,5)
    y = [[dot(row,h) for row in w] for w in wt]
    old = [[dot(row,k) for row in w for k in right] for w in wt]
    equations = basis([y[i]+[-x for x in old[i]] for i in slots])
    correction = [[0]*16 for j in range(4)]
    for row in equations:
        pivot = next(i for i,x in enumerate(row) if x)
        assert pivot<4
        correction[pivot]=row[4:]
    output = []
    for r,((a,_,_),b,w) in enumerate(zip(terms,v,old)):
        projected = [dot(row,k) for row in b for k in left]
        adjusted = [x+dot(y[r],coef) for x,coef in zip(w,zip(*correction))]
        if r in slots:
            assert not any(adjusted)
        if any(projected) and any(adjusted):
            output.append((a,projected,adjusted))
    return output


def test(path):
    source = load(path)
    print(path.name,flush=True)
    overall = None
    for side in (0,1):
        ts = oriented(source,side)
        fixed,wt = matrices(ts,5)
        other = [c for _,_,c in ts]
        dead = defaultdict(int)
        for r,rows in enumerate(fixed):
            s=basis(rows)
            if len(s)==1:
                dead[s[0]] |= 1<<r
        regions=large_flats(other)
        generic_bound=max([4]+[s.bit_count() for s in regions])
        best = -1
        rank_cache = {}
        packed_other = [pack(normalize(v)[1]) for v in other]
        for h,z in sorted(dead.items(),key=lambda pair:-pair[1].bit_count()):
            y = [[dot(w,h) for w in rows] for rows in wt]
            independent=[]
            for i in range(len(ts)):
                if not z>>i&1 and len(basis([y[j] for j in independent]+[y[i]]))>len(independent):
                    independent.append(i)
            if len(independent)+z.bit_count()>best:
                best = len(independent)+z.bit_count()
                chosen=(h,independent)
            # Check every larger compatible subset. At most four independent
            # surviving evaluations can determine the free correction.
            # A better alive subset is dependent. Extending its reduced
            # span to rank four gives at least five columns in one listed flat.
            eligible = sum(1<<i for i,ev in enumerate(y) if any(ev) and not (z>>i & 1))
            checked = set()
            def admissible(subset):
                if subset in checked:
                    return False
                checked.add(subset)
                if rank(packed_other[i] for i in subset)>len(independent):
                    return False
                if subset not in rank_cache:
                    rank_cache[subset] = len(basis(other[i] for i in subset))
                return rank_cache[subset] == len(basis(y[i] for i in subset))
            for region in sorted(regions,key=int.bit_count,reverse=True):
                alive = selected(region & eligible)
                lower = best+1-z.bit_count()
                for size in range(len(alive),lower-1,-1):
                    hit = next((subset for subset in combinations(alive,size)
                                if admissible(subset)),None)
                    if hit is not None:
                        best = z.bit_count()+size
                        chosen = (h,hit)
                        break
        assert generic_bound <= best
        out = witness(ts,*chosen)
        assert len(out)==len(ts)-best
        print('fixed side',side,'generic upper',generic_bound,'removed',best,
              'remaining',len(out),'kernel',list(map(str,chosen[0])),
              'correction slots',[i+1 for i in chosen[1]],flush=True)
        if overall is None or len(out)<len(overall):
            overall = out
    return overall


if __name__=='__main__':
    import argparse,json
    parser=argparse.ArgumentParser()
    parser.add_argument('seed',type=Path)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    scheme=test(args.seed)
    if args.output:
        args.output.write_text(json.dumps(scheme,default=str)+'\n')
