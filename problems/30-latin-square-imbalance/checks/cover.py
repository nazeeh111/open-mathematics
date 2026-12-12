"""Reconstruct the Lean order-16 exact-cover data and replay every branch."""
from collections import Counter
from pathlib import Path
import re

from mixed import orders


def packed(items, width):
    value = 0
    for i, item in enumerate(items):
        assert 0 <= item < (1 << width)
        value |= item << (width*i)
    return value


def unpack(value, width, i):
    return (value >> (width*i)) % (1 << width)


def profiles():
    # Match the canonical orientation used in Lean. Check it against the
    # article's ordering, allowing either sign of the column multiplier.
    choices = []
    for b, order in enumerate(orders(17)):
        t = min(b,16-b)
        code = [None]
        for x in range(1,17):
            v = (4*x-2*t-1) % 68
            y = (min(v,68-v)-1)//2 - int(x>t)
            code.append(y if b==t else 15-y)
        assert code==order or code[1:]==order[:0:-1]
        choices.append(code)
    return choices


def read():
    root = Path(__file__).resolve().parents[1]
    source = (root/"lean"/"CoverData.lean").read_text()
    words = [int(x,16) for x in re.findall(r"0x[0-9a-f]+",source)]
    assert len(words)==17+17+34+4
    base, args, masks = words[:17], words[17:34], words[34:68]
    inverse, first, second, bits = words[68:]
    assert inverse==packed((pow(i+1,-1,17) for i in range(16)),5)
    assert all(unpack(bits,4,(1 << i)%19)==i for i in range(16))
    return base,args,masks,first,second


def make():
    base,args,words,first,second = read()
    candidates = {}
    slots = [[None]*34 for _ in range(256)]
    for b,P in enumerate(profiles()):
        assert base[b]==packed(P[1:],4)
        assert args[b]==packed((P.index(y) for y in range(16)),5)
        for sign in (0,1):
            t = 2*b+sign
            column_masks = []
            for u in range(16):
                ranks = tuple(P[(u+1)*pow(i+1,1-2*sign,17)%17] for i in range(16))
                mask = sum(1 << (16*i+y) for i,y in enumerate(ranks))
                assert mask not in candidates
                candidates[mask] = ranks
                column_masks.append(mask)
                for i,y in enumerate(ranks):
                    assert unpack(args[b],5,y)*pow(i+1,2*sign-1,17)%17==u+1
                    cell = 16*i+y
                    assert slots[cell][t] is None
                    slots[cell][t] = mask
            assert words[t]==packed(column_masks,256)
    assert len(candidates)==544 and all(all(row) for row in slots)
    return candidates,slots,first,second


def check():
    cols,slots,first,second = make()
    histogram = Counter()
    visited = Counter()

    def walk(used,count,dist):
        visited[count] += 1
        assert used.bit_count()==16*count
        if count==16:
            assert dist not in (90,92)
            histogram[dist] += 1
            return
        # The two lookup tables merely select a cell. Each step checks
        # that the cell is unused and tries all ways of covering it.
        divisor = unpack(first,12,used%263)
        cell = unpack(second,8,(used%divisor)%2303)
        assert not (used >> cell)&1
        for mask in slots[cell]:
            if not used & mask:
                P = cols[mask]
                walk(used | mask, count+1, dist+abs(P[0]-P[15]))

    walk(0,0,0)
    assert histogram=={16:12,44:12,68:8,88:8,104:12,116:8,124:8,128:12}
    assert sum(visited.values())==1427
    print("Checked all 544 masks, 1,427 search nodes and 80 covers.")
    print("Ordinary distance at 1 and -1 modulo 17",dict(sorted(histogram.items())))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    check()
