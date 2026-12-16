#!/usr/bin/env python3
"""Map a zero-based message number to one of the certified C7 words."""
from bisect import bisect_right
from functools import cache
from itertools import accumulate
from collections import deque
from math import prod
from verify import (DATA, Grammar, SEED, check, combine, convolution, digits,
                    factor, histogram, mask, read, ten_words, turn)


class Encoder:
    """The order below is for random access. The existence proof permits any order."""
    def __init__(self, path=DATA / "code.json.gz"):
        doc = read(path)
        self.factors = [factor(f) for f in doc["factors"]]
        self.books = doc["books"]
        self.ten = {"outside": [], "inside": []}
        for a, b in sorted(ten_words()):
            kind = "inside" if mask(a) & mask(b) else "outside"
            self.ten[kind].append((a, b))
        sides = {"2": (sum(map(len, self.ten.values())), len(self.ten["outside"]))}
        self.hs = list(map(histogram, self.factors))
        self.cuts = {}
        for key, rows in self.books.items():
            sizes, odds = [], []
            for row in rows:
                t = (0, 1, 0, 0)
                for a in row:
                    t = convolution(t, self.hs[a])
                sizes.append(sum(t))
                odds.append(t[0]+t[2])
            sides[key] = sum(sizes), sum(odds)
            self.cuts["outside", key] = list(accumulate(odds))
            self.cuts["inside", key] = list(accumulate(s-q for s, q in zip(sizes, odds)))
        self.g = Grammar(sides,doc.get("switches",[]),doc.get("variants"),doc.get("links",[]),doc.get("copies",[]))
        self.size = self.g.mass
        self.template = None
        if path == DATA / "code.json.gz":
            from renewal import verify_both
            self.direct_info,self.template = verify_both(self.g)
            self.parts = {0:[],-1:[]}
            for key,terms in [(0,self.g.direct_rows),(-1,self.g.template_rows)]:
                for u in terms:
                    h = sum(self.g.widths[i] for i in u if i in self.g.fillings)//5
                    size = prod(self.g.weights[i] for i in u if i not in self.g.fillings)
                    self.parts[key].append((u,h,size))
        check(self.size == int(doc["M"]), "incorrect declared cardinality")
        self.ends = [None if rs is None else
                     list(accumulate(prod(self.g.weights[i] for i in row) for row in rs))
                     for rs in self.g.rows]

    @staticmethod
    def select(ends, rank):
        i = bisect_right(ends, rank)
        return i, rank - (ends[i-1] if i else 0)

    def flat(self, kind, key, rank):
        if key == "2":
            # Exchanged pairs are already in the emitted coordinates.
            return self.ten[kind][rank]
        i, rank = self.select(self.cuts[kind, key], rank)
        row = self.books[key][i]
        tails = [(0, 1, 0, 0)]
        for a in reversed(row):
            tails.append(convolution(self.hs[a], tails[-1]))
        word = []
        prefix = 1
        for j, a in enumerate(row):
            tail = tails[len(row)-j-1]
            for x in self.factors[a]:
                # The higher-width books store preimages, never raw emitted points.
                y = turn(x)
                state = combine(prefix, mask(y))
                n = sum(v for b, v in enumerate(tail)
                        if bool(combine(state, b) & 1) == (kind == "inside"))
                if rank < n:
                    word.append(y)
                    prefix = state
                    break
                rank -= n
            else:
                raise ValueError("parity unranking failed")
        check(rank == 0 and bool(prefix & 1) == (kind == "inside"), "leaf rank")
        return tuple(word)

    def blocks(self, i, rank):
        check(type(rank) is int and 0 <= rank < self.g.weights[i], "message outside range")
        if i in self.g.leaves:
            kind, key = self.g.leaves[i]
            if kind == "free":
                return self.blocks(self.g.fillings[i],rank)
            if kind == "base":
                return (SEED[key][rank],)
            return self.flat(kind, key, rank)
        j, rank = self.select(self.ends[i], rank)
        parts = []
        for t in reversed(self.g.rows[i][j]):
            rank, r = divmod(rank, self.g.weights[t])
            parts.append(self.blocks(t, r))
        check(rank == 0, "product rank")
        return tuple(x for p in reversed(parts) for x in p)

    def word(self, rank):
        word = tuple(d for a in self.blocks(self.g.root, rank) for d in digits(a))
        check(len(word) == 700, "wrong word length")
        return word


    def short(self,rank):
        points=self.blocks(self.g.direct_root,rank)
        check(len(points)==70,'short length')
        return tuple(d for x in points for d in digits(x))

    def direct(self,j,rank):
        if j==1:
            return ((SEED[1]+SEED[2]+SEED[3])[rank],)
        if j==70:
            return self.blocks(self.g.direct_root,rank)
        if j in (16,35):
            i=self.g.intern['free',str(5*j)]
            return self.blocks(i,rank)
        name=str(j)
        q=self.g.sides[name][1]
        return self.flat('outside',name,rank) if rank<q else self.flat('inside',name,rank-q)

    @cache
    def schedule(self,n,practical):
        from renewal import BLOCKS, counts
        if practical:
            from finite import begin
            return begin(self.direct_info,self.g.sides,n,self.template)
        return counts(self.g.template_coeff,n), [1 if k<BLOCKS else -1 for k in range(n+1)]

    def generated(self,n,rank,*,practical=False):
        """Random access at n blocks. Open positions precede the unused suffix."""
        from renewal import BLOCKS
        sizes,choices=self.schedule(n,practical)
        check(type(rank) is int and 0<=rank<sizes[n],'message outside recurrence range')
        available=deque(range(n))
        dest=[None]*n
        while available:
            left=len(available)
            j=choices[left]
            if j>0:
                idx,rank=divmod(rank,sizes[left-j])
                for point in self.direct(j,idx):
                    dest[available.popleft()]=point
                check(len(available)==left-j,'product factor length')
                continue
            for row,h,m in self.parts[j]:
                more=sizes[left-BLOCKS+h]
                if rank < m*more:
                    idx,rank=divmod(rank,more)
                    break
                rank-=m*more
            else:
                raise ValueError('template selection failed')
            fixed=[]
            for i in reversed(row):
                if i in self.g.fillings:
                    fixed.append((None,)*(self.g.widths[i]//5))
                else:
                    idx,z=divmod(idx,self.g.weights[i])
                    fixed.append(self.blocks(i,z))
            check(idx==0,'template product rank')
            open_positions=[]
            for sub in reversed(fixed):
                for point in sub:
                    slot=available.popleft()
                    if point is None:
                        open_positions.append(slot)
                    else:
                        dest[slot]=point
            check(len(open_positions)==h and len(available)==left-BLOCKS,'template positions')
            available.extendleft(reversed(open_positions))
        check(rank==0 and None not in dest,'unfinished message')
        return tuple(d for x in dest for d in digits(x))


if __name__ == "__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--short',action='store_true',help='direct length 350')
    group.add_argument('--blocks',type=int,help='ordinary recurrence at n five-letter blocks')
    group.add_argument('--finite',type=int,help='recurrence with product starts at n five-letter blocks')
    parser.add_argument('rank',type=lambda z:int(z,0),nargs='*')
    args=parser.parse_args()
    code=Encoder()
    if args.short:
        size=code.g.direct_mass
        emit=code.short
    elif args.blocks is not None or args.finite is not None:
        practical=args.finite is not None
        n=args.finite if practical else args.blocks
        size=code.schedule(n,practical)[0][-1]
        emit=lambda i:code.generated(n,i,practical=practical)
    else:
        size=code.size
        emit=code.word
    for rank in args.rank or [0,size-1]:
        print("".join(map(str,emit(rank))))
