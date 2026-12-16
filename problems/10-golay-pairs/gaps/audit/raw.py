"""Direct all-length-through-16 diagnostic. No mask equation, mirror,
partition, or recurrence used in generating pairs."""
from collections import defaultdict, Counter
from pathlib import Path
from json import loads

expected={(n,b):c for line in Path('pinned/small.jsonl').read_text().splitlines()
                 for n,b,c,*_ in loads(line)['survivors'] if n<=16}
actual=Counter()
for n in range(2,17):
    by_vector=defaultdict(list)
    for x in range(1<<n):
        # At lag n-r the overlap consists of the low r and the high r signs.
        vector=tuple(r-2*((x^(x>>(n-r)))&((1<<r)-1)).bit_count() for r in range(1,n))
        by_vector[vector].append(x)
    total=0
    for key,words in by_vector.items():
        partners=by_vector.get(tuple(-r for r in key),())
        total+=len(words)*len(partners)
        for y in partners:
            for x in words:
                if (x^y)&1: continue
                agreements=[i for i in range(n) if not ((x^y)>>i)&1]
                assert n%2==0 and len(agreements)==n//2
                gap=1+max(agreements)-len(agreements)
                if 1<=gap<=5:
                    b=sum(1<<(i-n//2) for i in agreements if 2*i>=n)
                    actual[n,b]+=1
    print(n,total)
assert actual==expected
print(sorted(actual.items()))
