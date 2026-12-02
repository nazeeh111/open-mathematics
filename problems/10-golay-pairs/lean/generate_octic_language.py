"""Construct certificates for the four recorded F13 octic filters at roots 5 and 8.

The generator finds reachable histories, prunes backward from zero-padded
acceptance to enumerate length-26 blocks, and labels the product graph.
Lean checks all state transitions and Gram identities independently.
"""
from collections import deque
from itertools import product
from pathlib import Path
from generate_filter_language import signs, digit

HERE = Path(__file__).resolve().parent
MARK = '-- BEGIN VERIFIED OCTIC TABLES'
FIELDS = [(1,3,5,4,5,10,12,2,5), (1,3,5,2,1,6,1,11,8),
          (1,10,5,9,5,3,12,11,5), (1,10,5,11,1,7,1,2,8)]


def case(w, root):
    def valid(h, d):
        total = 0
        for i in range(9):
            a,b = signs(d)
            total += w[8-i]*a - root*w[i]*b
            h,d = divmod(h,5)
        return total % 13 == 0

    def nxt(h,d):
        return (5*h+d) % 5**8

    graph = {}
    states = [0]
    seen = {0}
    final = set()
    for h in states:
        graph[h] = {d: nxt(h,d) for d in range(1,5) if valid(h,d)}
        for k in graph[h].values():
            if k not in seen:
                seen.add(k)
                states.append(k)
        current = h
        for _ in range(8):
            if not valid(current,0):
                break
            current=nxt(current,0)
        else:
            final.add(h)
    good=set(final)
    while True:
        extended=good|{h for h,e in graph.items() if any(k in good for k in e.values())}
        if extended == good:
            break
        good=extended
    layer=[(0,())]
    for _ in range(26):
        layer=[(k,p+(d,)) for h,p in layer for d,k in graph[h].items() if k in good]
    blocks=sorted(p for h,p in layer if h in final)
    assert len(blocks)==4
    first=tuple(map(signs,blocks[0]))
    opposite=tuple(digit(-a,-b) for a,b in first)
    second=tuple(map(signs,next(b for b in blocks if b not in (blocks[0],opposite))))
    u=[[(a[c]+b[c])//2 for c in (0,1)] for a,b in zip(first,second)]
    v=[[(a[c]-b[c])//2 for c in (0,1)] for a,b in zip(first,second)]
    assert all((x[0]!=0)==(x[1]!=0) for x in u)
    masks=[sum(1<<j for j in range(26) if u[j][0]),
           *(sum(1<<j for j in range(26) if u[j][c]+v[j][c]<0) for c in (0,1))]
    assert set(blocks)=={tuple(digit(e*u[j][0]+f*v[j][0],e*u[j][1]+f*v[j][1]) for j in range(26))
                         for e,f in product((-1,1),repeat=2)}
    proper={b[:j] for b in blocks for j in range(26)}
    entries=[(0,())]; index={entries[0]:0};data=[]
    for h,p in entries:
        assert (h in final)==(p==())
        ptrs=[]
        for d in range(1,5):
            if d not in graph[h]:
                ptrs.append(0);continue
            ext=(p+(d,)) if p is not None else None
            prefix=() if ext in blocks else ext if ext in proper else None
            target=graph[h][d],prefix
            if target not in index:
                index[target]=len(entries);entries.append(target)
            ptrs.append(index[target])
        # Rolling base-five stores the newest prefix digit at the low end.
        px=0
        for d in (p or ()): px=5*px+d
        data.append((h,0 if p is None else px+1,ptrs))
    return masks,data


def generate():
    tables=[]
    for w in FIELDS:
        for root in (5,8):
            masks,table=case(w,root)
            tables.append(([root,list(w),*masks],table))
    lines=[MARK,'','set_option Elab.async false','']
    for i,((root,w,u,a,b),table) in enumerate(tables):
        lines.extend([f'private def code{i} : Code := ⟨{root}, {w}, {u:#x}, {a:#x}, {b:#x}⟩',
                      f'private def scheme{i} : Scheme := ⟨26, 8, 13, code{i}⟩',
                      f'private def table{i} : List Node := ['])
        lines.append(',\n'.join(f'  node 8 26 {h} {p} {ptr}' for h,p,ptr in table))
        lines.extend([']','', 'set_option maxRecDepth 10000 in','set_option maxHeartbeats 0 in',
                      f'private theorem ck{i} : checked scheme{i} table{i} = true := by decide',''])
    names=[f'code{i}' for i in range(8)]
    lines.extend(['def octicCodes : List Code := ['+', '.join(names)+']','',
                  'private theorem certified (c : Code) (h : c ∈ octicCodes) :',
                  '    ∃ t, checked ⟨26,8,13,c⟩ t = true := by',
                  '  simp only [octicCodes,List.mem_cons,List.not_mem_nil,or_false] at h',
                  '  rcases h with '+' | '.join(['rfl']*8)])
    lines.extend(f'  · exact ⟨table{i},ck{i}⟩' for i in range(8))
    lines.extend(['','-- END VERIFIED OCTIC TABLES',''])
    dest=HERE/'OcticLanguage.lean'
    before,after=dest.read_text().split(MARK)
    after=after.split('-- END VERIFIED OCTIC TABLES')[1]
    dest.write_text(before+'\n'.join(lines).rstrip('\n')+'\n\n'+after.lstrip('\n'))
    print([len(t) for _,t in tables])

if __name__=='__main__':
    generate()
