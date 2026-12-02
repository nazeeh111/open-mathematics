"""Count ordered tuples of disjoint nonempty directed paths by occupied vertices."""
from collections import Counter
from itertools import permutations
from math import comb

def profile(rows):
    result = Counter()
    vertices = range(len(rows))
    for used in range(1, len(rows) + 1):
        for word in permutations(vertices, used):
            mandatory = sum(not (rows[a] >> b & 1) for a, b in zip(word, word[1:]))
            optional = used - 1 - mandatory
            for extra in range(optional + 1):
                result[used, mandatory + 1 + extra] += comb(optional, extra)
    return result

if __name__ == '__main__':
    rows = [sum(1 << ((i+d) % 7) for d in (1,2,4)) for i in range(7)]
    before = profile(rows)
    rows[0] ^= 2
    rows[1] ^= 1
    after = profile(rows)
    for used in range(1,8):
        print(used, [after[used,k]-before[used,k] for k in range(1,used+1)])
