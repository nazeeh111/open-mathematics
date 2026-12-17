"""Compare independent production logs and per-case outputs from the pinned C++."""
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

def audit(n, h, size):
    tag = "length10" if n == 10 else f"h{h}-{size}"
    root = Path(sys.argv[1])
    lines = (root / f"{tag}.log").read_text().splitlines()
    assert lines[-1].startswith(f"n={n} h={h} size={size} "), tag
    masks = [1 + sum(1<<i for i in c) for c in combinations(range(1,h),size-1)]
    keys = {(mask,d) for mask in masks for d in range(h)
            if gcd(h,d)<=2 and not (n==170 and h==8 and mask==85)
            and not (h==6 and (mask==21 or (mask|(mask>>3))&7!=7))}
    independent = {}
    hits = set()
    for line in lines[:-1]:
        words = line.split()
        if words[0] == "SURVIVOR":
            assert n==10
            p,q = [sum(1<<int(i) for i in w[2:].rstrip(',').split(',')) for w in words[-2:]]
            hits.add((int(words[3][2:]),int(words[4][2:]),p,q))
            continue
        assert words[0] == "case"
        N,H,R,T,d,dim,*outputs,last,single,found = map(int, words[1:])
        assert (N,H,R) == (n,h,size)
        assert (T,d) not in independent
        assert 0<=found<=single<=last
        if dim<0:
            assert not (any(outputs) or last)
        independent[T,d] = dim,outputs,last,single,found
    assert independent.keys()==keys, (tag, independent.keys()^keys)
    if n==170:
        assert all(not row[-1] for row in independent.values())
    match_count = 0
    native = root / f"{tag}.native"
    if not native.exists():
        raise FileNotFoundError(native)
    else:
        diag = (root / f"{tag}.diag").read_text().splitlines()
        assert not any("runtime error" in line for line in diag)
        header = diag[0].split()
        assert header[:2] == ["basis",str(h)] and header[-2]=="total"
        middle = (n+2*h-1)//(2*h) + int(n==170 and (size==4 or h==6))
        order = [2*middle,middle]
        while order[-1]>1:
            order.append((order[-1]+1)//2)
        order.reverse()
        data = [tuple(map(int,field.split(","))) for field in header[2:-2]]
        assert [a for a,_ in data]==order
        rank = 0
        for a,b in data:
            rank += b
            assert rank==(h*a+1)//2-1
        assert rank==int(header[-1])
        seen = set()
        actual_hits = set()
        for line in native.read_text().splitlines():
            kind, H, T, d, *fields = line.split()
            key = int(T),int(d)
            assert int(H)==h
            if n==10 and key==(1,0):
                # Native control also emits delta zero, an empty space.
                assert kind=="gap"
                seen.add(key)
                continue
            dim,outputs,last,single,found = independent[key]
            if kind=="hit":
                actual_hits.add((*key,*map(lambda w:int(w,16),fields)))
                continue
            assert key not in seen
            seen.add(key)
            if kind=="gap":
                assert dim==-1
                continue
            assert kind=="end"
            assert dim>=0 and int(fields[0])==found
            levels = [tuple(map(int,cell.split(","))) for cell in fields[1:]]
            assert sum(inc for inc,_,_,_ in levels)==dim
            assert sum(inc for inc,_,_,_ in levels[:-1])<dim or len(levels)==1
            assert len(levels)<=len(outputs)==len(order)
            for j,(inc,nodes,consistent,children) in enumerate(levels):
                assert (0<=consistent<=nodes and consistent<=children and
                        nodes==(1<<inc if j==0 else outputs[j-1]))
                assert children==outputs[j], (tag,key,j,children,outputs[j])
            assert levels[-1][-1]==last
            assert not any(outputs[len(levels):])
        assert seen==(keys|({(1,0)} if n==10 else set()))
        assert hits==actual_hits
        match_count=len(seen)
    print(f"{tag} allowed={len(keys)} nonempty={sum(row[0]>=0 for row in independent.values())} "
          f"last={sum(row[-3] for row in independent.values())} "
          f"weight={sum(row[-2] for row in independent.values())} "
          f"binary={sum(row[-1] for row in independent.values())} "
          f"native_records_matched={match_count}")

if __name__ == "__main__":
    assert __debug__ and len(sys.argv)==2
    for data in [(10,3,1),(170,6,3),(170,7,3),*((170,h,4) for h in range(8,17)),(170,7,4)]:
        audit(*data)
