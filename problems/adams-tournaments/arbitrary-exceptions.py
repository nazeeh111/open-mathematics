"""Simultaneous direct cycle census for all two-apex orientations at bulk size six."""
from itertools import combinations, permutations

n = 8
pairs = [(i,j) for i,j in combinations(range(n),2) if j>=6]
index = {pair:bit for bit,pair in enumerate(pairs)}
last = (1<<len(pairs))-1


def census(flip):
    output = [[0]*(n+1) for _ in range(last+1)]
    for length in range(3,n+1):
        for chosen in combinations(range(n),length):
            for tail in permutations(chosen[1:]):
                word = chosen[:1]+tail
                fixed = required = 0
                for u,v in zip(word,word[1:]+word[:1]):
                    pair = min(u,v),max(u,v)
                    if max(u,v)>=6:
                        bit = 1<<index[pair]
                        fixed |= bit
                        if u<v:
                            required |= bit
                    else:
                        forward = (u//2==v//2 and u<v) or (v//2-u//2)%3==1
                        if forward == (pair==flip):
                            break
                else:
                    free = last^fixed
                    subset = free
                    while True:
                        output[required|subset][length] += 1
                        if subset==0:
                            break
                        subset = (subset-1)&free
    return output


base = census(None)
strong = {mask for mask,counts in enumerate(base) if counts[n]}
passed = set()
for edge in [(u,v) for u in (0,1) for v in (2,3)]:
    after = census(edge)
    for mask in strong:
        if all(sum(after[mask][j:])<sum(base[mask][j:]) for j in range(3,n+1)):
            passed.add(mask)
print("attachments",last+1,"strong",len(strong),"common descent over selected quotient arc",len(passed))
