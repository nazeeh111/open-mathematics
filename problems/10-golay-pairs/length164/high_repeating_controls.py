"""Independent lag-partition controls, including an actual length10 Golay pair."""
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from golay_support import product
from deflate import pair_from_quads


def reverse(a,n):return int(f'{a:0{n}b}'[::-1],2)


def partners(s,n):
    # Enumerate all partitions directly for small n, without elimination.
    occupied=[i for i in range(n) if s>>i&1]
    out=set()
    for assignment in range(1<<(len(occupied)-1)):
        v=1
        for j,i in enumerate(occupied[1:]):
            if assignment>>j&1:v|=1<<i
        good=True
        for lag in range(1,n):
            starts=s&(s>>lag)
            if ((starts&(v^(v>>lag))).bit_count()^starts.bit_count())%2:
                good=False;break
        if good:
            t=v^reverse(s^v,n)
            out.add(t)
    return out


if __name__=='__main__':
    a,b=pair_from_quads('P P -P Q Q*'.split());n=10;J=(1<<n)-1
    s=J^a^b;t=J^a^reverse(b,n)
    if not s&1:s^=J;t^=J
    if not t&1:
        # Alternating both rows complements only the reversal selector.
        t^=J
    assert t in partners(s,n)
    assert product(s,t)^product(J,s&t)==1<<(n-1)
    print('actual length10 positive selector/partition control passed')
    # Full-coefficient checks of every archived C++ survivor are independent of
    # the lag equations used to generate it.
    path=Path(__file__).with_name('high_repeating.full.txt.gz')
    count=0
    import gzip
    for line in gzip.open(path,'rt').read().splitlines():
        if not line.startswith('pair '):continue
        _,label,seed,ss,tt=line.split();s,t=int(ss,16),int(tt,16)
        assert product(s,t)==product((1<<164)-1,s&t)
        assert s^reverse(s,164)==t^reverse(t,164)==(1<<164)-1
        assert s&((1<<82)-1)==s>>82
        count+=1
    print('archived C++ survivors checked via ordinary polynomial identity',count)
