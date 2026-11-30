"""Test rank-three group-word reductions of residual commutators."""
from functools import cache
from itertools import combinations
from first_residual_module import Group
from tree_reduction import candidates


class Reducer:
    def __init__(self):
        group=Group()
        self.tables={}
        for alphabet in combinations('0123',3):
            words=[''.join(alphabet[i] for i in w) for w in group.words]
            transitions={x:group.right_marks[i] for i,x in enumerate(alphabet)}
            self.tables[alphabet]=(words,transitions)

    def sweep(self,word,alphabet):
        geodesic,actions=self.tables[alphabet]
        out=[]
        pos=0
        for x in word:
            if x in actions:
                pos=actions[x][pos]
            else:
                out.extend((geodesic[pos],x))
                pos=0
        out.append(geodesic[pos])
        return ''.join(out)

    @cache
    def normalize(self,word):
        while True:
            before=word
            for abc in self.tables:
                word=self.sweep(word,abc)
            if before==word:
                return word


def main():
    reducer=Reducer()
    @cache
    def value(digits):
        if len(digits)==1:
            return digits
        left=value(digits[:-1])
        return reducer.normalize((left+digits[-1])*2)
    # A G3 normal form may be longest for another alphabet order. Relabeling
    # the marks produces additional equally legitimate tests.
    from itertools import permutations
    words=sorted(w for p in ('01203','0123') for w in candidates(p,11))
    first={}
    for w in words:
        v=value(w)
        if not v:
            first[w]='0123'
    print('Direct zero results:',len(first),flush=True)
    remaining=set(words)-set(first)
    for perm in permutations('0123'):
        if perm==tuple('0123'):continue
        trans=str.maketrans('0123',''.join(perm))
        for w in sorted(remaining):
            if not value(w.translate(trans)):
                remaining.remove(w)
                first[w]=''.join(perm)
        value.cache_clear()
        reducer.normalize.cache_clear()
    print('Zeros across marking permutations:',len(first))
    print('Remaining:',len(remaining))

if __name__=='__main__':
    main()
