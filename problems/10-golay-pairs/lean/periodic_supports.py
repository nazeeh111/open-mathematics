"""Classify agreement blocks by the parity test at every odd repetition count."""
import argparse
from collections import Counter
import json


def occupied(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def reverse(mask, width):
    return sum(1 << (width-1-i) for i in occupied(mask))


def multiply(a,b):
    value=0
    for i in occupied(a):
        value ^= b << i
    return value


def basis(rows):
    pivots={}
    for row in rows:
        while row:
            i=row.bit_length()-1
            if i not in pivots:
                pivots[i]=row
                break
            row ^= pivots[i]
    return pivots


def member(row,pivots):
    while row:
        value=pivots.get(row.bit_length()-1)
        if value is None:
            return False
        row ^= value
    return True


def first_repeat(width, h):
    """Return the least odd repetition count passing parity, or None."""
    assert 0<h<1<<width and h.bit_count()%2==0
    hr=reverse(h,width)
    lo_mask=(1<<width)-1
    # Pack the low coefficient block above its outgoing w-1 carry bits.
    def pack(value):
        return ((value & lo_mask) << (width-1)) | (value >> width)

    moves=[]
    center=[]
    for i in occupied(h):
        left=hr << i
        right=h << (width-1-i)
        moves.extend((pack(left),pack(right)))
        center.append((left ^ right) & lo_mask)
    target=multiply(h,hr)&lo_mask
    carry=[]
    for m in range(width):
        if member(target,basis(center+carry)):
            return 2*m+1
        space=basis(moves + [r << (width-1) for r in carry])
        updated=[row for i,row in space.items() if i<width-1]
        if len(updated)==len(carry):
            return None
        assert len(updated)>len(carry)
        carry=updated
    raise AssertionError("carry-space chain exceeded its dimension")


def direct(width,h,p):
    """Independent test using all ordinary positive-lag edge equations."""
    n=width*p
    support=sum(h << (j*width) for j in range(p))
    rows=[]
    for k in range(1,n):
        es=support & (support>>k)
        rows.append(((es ^ (es<<k)) << 1) | (es.bit_count()%2))
    return not member(1,basis(rows))


def normalized(width):
    if width%2 or width<=0:
        raise ValueError("normalized mirror selectors need positive even width")
    for bits in range(1<<(width//2-1)):
        lower=1|(bits<<1)
        yield lower | reverse(lower ^ ((1<<(width//2))-1),width)


def summarize(width, direct_check=False, spot=False):
    counts=Counter()
    accepted=[]
    examples={}
    for h in normalized(width):
        first=first_repeat(width,h)
        if direct_check:
            for p in range(1,2*width+4,2):
                assert direct(width,h,p)==(first is not None and first<=p),(width,h,p,first)
        examples.setdefault(first,h)
        counts[first]+=1
        if first is not None:
            accepted.append((hex(h),first))
    if spot:
        for first,h in examples.items():
            tests=(1,3,2*width+1) if first is None else set([1,max(1,first-2),first,first+2])
            for p in tests:
                assert direct(width,h,p)==(first is not None and first<=p),(width,h,p,first)
    return {"width":width,"normalized":sum(counts.values()),
            "first_repeat_counts":{str(k):v for k,v in counts.items()},
            "passes":accepted}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width",type=int,nargs="+")
    cli.add_argument("--direct",action="store_true")
    cli.add_argument("--spot",action="store_true",help="independent checks at each attained threshold")
    args=cli.parse_args()
    for w in args.width:
        if w<=0 or w%4:
            cli.error("choose positive widths divisible by four")
        print(json.dumps(summarize(w,args.direct,args.spot),sort_keys=True),flush=True)
