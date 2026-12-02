"""Possible joint two-unit prefix coefficients on opposite sides of four swaps."""
from itertools import permutations


def local_histories():
    ids = tuple(range(4))
    cycles = [p for k in range(2,5) for p in permutations(ids,k) if p[0]==min(p)]
    records = set()

    def visit(current, used, counts):
        records.add((used, counts[-1]-1))
        for c in cycles:
            next_row = list(current)
            added = 0
            for p,m in enumerate(c):
                w = current[c[(p+1)%len(c)]]
                if w//2 == m//2:
                    break
                next_row[m]=w
                added |= 1<<(4*m+w)
            else:
                if used & added:
                    continue
                moving = sum(1<<m for m in c)
                following = [counts[s&~moving]+(counts[s] if s&moving==moving else 0)
                             for s in range(16)]
                visit(next_row, used | added, following)
    visit(ids,0,[1]*16)
    return records


def resources():
    histories = local_histories()
    possible={}
    for old,a in histories:
        for new,b in histories:
            swapped = ((new & 0x5555)<<1) | ((new & 0xaaaa)>>1)
            if not old & swapped:
                used=old.bit_count()+new.bit_count()
                possible[a,b]=min(used,possible.get((a,b),9))
    return possible


if __name__=='__main__':
    allowed=resources()
    for a in sorted({x for x,_ in allowed}):
        print(a, sorted(y for x,y in allowed if x==a))
