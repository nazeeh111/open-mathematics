"""Check the odd-cycle packing formula against direct ordered path tuples."""
from itertools import combinations, permutations
from math import comb


def cycles(rows):
    result = []
    n = len(rows)
    for size in range(3,n+1,2):
        for subset in combinations(range(n),size):
            for tail in permutations(subset[1:]):
                word = (subset[0],)+tail
                if all(rows[u] >> v & 1 for u,v in zip(word,word[1:]+word[:1])):
                    result.append(sum(1 << u for u in word))
    return result


def packet_counts(rows):
    n = len(rows)
    groups = {(0,0):1}
    for mask in cycles(rows):
        for (used,count), multiplicity in list(groups.items()):
            if not used & mask:
                key = (used | mask,count+1)
                groups[key] = groups.get(key,0)+multiplicity
    answer = []
    for k in range(n+1):
        answer.append(sum(multiplicity * (2*k)**count * (k+1)**(n-used.bit_count())
                          for (used,count),multiplicity in groups.items()))
    return answer


def direct(rows):
    n = len(rows)
    profiles = [1]+[0]*n
    for length in range(1,n+1):
        for word in permutations(range(n),length):
            forced = sum(not (rows[u] >> v & 1) for u,v in zip(word,word[1:]))
            for k in range(forced+1,length+1):
                profiles[k] += comb(length-1-forced,k-1-forced)
    return [sum(comb(k,j)*profiles[j] for j in range(k+1)) for k in range(n+1)]


if __name__ == '__main__':
    for n in range(1,6):
        pairs = list(combinations(range(n),2))
        for bits in range(1 << len(pairs)):
            rows = [0]*n
            for i,(u,v) in enumerate(pairs):
                if bits >> i & 1:
                    u,v = v,u
                rows[u] |= 1 << v
            assert packet_counts(rows) == direct(rows)
        print(n,1 << len(pairs),'labelled tournaments verified')
