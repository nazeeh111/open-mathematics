"""Extreme median endpoints over a transitive interior. Bit 1: u beats i, bit 2: v beats i."""
from itertools import product
from functools import cache


def rows_for(word):
    n=len(word)+2
    u=n-1
    rows=[((1<<n)-1)^((1<<(i+1))-1) for i in range(n)]
    def reverse(i,j):
        rows[i]^=1<<j
        rows[j]^=1<<i
    reverse(0,u)
    for i,bits in enumerate(word,1):
        if bits&1:reverse(i,u)
        if not bits&2:reverse(0,i)
    return rows


def change(word):
    started=[0,0]
    totals=[0,0]
    for bits in word:
        for j in range(2):
            new=started[j]+bool(bits & (1<<j))
            if not bits & (1<<(1-j)):totals[j]+=new
            started[j]+=new
    return totals[0]-totals[1]


def median(rows):
    @cache
    def cost(s):
        return min((cost(s^(1<<v))+(rows[v]&s).bit_count()
                    for v in range(len(rows)) if s>>v&1),default=0)
    optimum=cost((1<<len(rows))-1)
    return optimum==sum((row&((1<<v)-1)).bit_count() for v,row in enumerate(rows))


def search(n):
    count=0
    witness=None
    for word in product(range(4),repeat=n-2):
        if word.count(1)!=1 or change(word)<0:continue
        # Moving the first or last endpoint across any prefix/suffix may not improve.
        if any(2*sum(bool(b&2) for b in word[:i])<i for i in range(1,len(word)+1)):continue
        if any(2*sum(not b&1 for b in word[-i:])<i for i in range(1,len(word)+1)):continue
        rows=rows_for(word)
        if median(rows):
            count+=1
            if witness is None or change(word)>witness[0]:witness=(change(word),word)
    return count,witness


if __name__=="__main__":
    for n in range(3,12):
        print(n,search(n),flush=True)

    from pathlib import Path
    from runpy import run_path
    counter=run_path(str(Path(__file__).with_name("feedback-cycle-count.py")))
    for t in range(2,9):
        word=(3,1)+(3,)*t+(2,2)+(0,)*(t+1)
        rows=rows_for(word)
        u=len(rows)-1
        before=counter["count"](rows,[0,u])
        after=counter["count"](counter["flip"](rows,0,u),[0,u])
        assert after-before==change(word)==8*4**t-19*2**t+5
        if t==2:assert median(rows)
        print("family",t,len(rows),before,after,after-before)
