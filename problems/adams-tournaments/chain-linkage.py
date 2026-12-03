"""Exact endpoint counts for a transitive exterior in its forward order."""
from collections import Counter
from itertools import product


def extend(state, letter):
    # Each position is unused, appended to path A, or appended to path B.
    # Bits in a letter name the triples which beat that exterior vertex.
    new = state.copy()
    for (a,b),count in state.items():
        if a >= 0 or letter & 1:
            new[letter,b] += count
        if b >= 0 or letter & 2:
            new[a,letter] += count
    return new


def terms(state):
    ab = ba = same = crossed = 0
    for (a,b),count in state.items():
        if a >= 0 and b == -1 and not a & 2:
            ab += count
        if b >= 0 and a == -1 and not b & 1:
            ba += count
        if min(a,b) >= 0:
            if not a & 1 and not b & 2:
                same += count
            if not a & 2 and not b & 1:
                crossed += count
    return ab,ba,same,crossed


def evaluate(word):
    state = Counter({(-1,-1):1})
    for letter in word:
        state = extend(state,letter)
    ab,ba,same,crossed = terms(state)
    return -1-3*ab-ba+4*(same-crossed), (ab,ba,same,crossed)


if __name__ == '__main__':
    for n in range(1,9):
        best = max((evaluate(w)[0],w) for w in product(range(4),repeat=n))
        print(n,best,flush=True)
        if best[0]>=0: break


def realization(word,mask):
    from pathlib import Path
    from runpy import run_path
    folder = Path(__file__).parent
    core = run_path(str(folder/"triangle-pair.py"))["core"](mask)
    edges = core - {(5,3)} | {(3,5)}
    rows = [0]*(6+len(word))
    for u,v in edges:
        rows[u] |= 1 << v
    for j,letter in enumerate(word,6):
        for i in range(j):
            u,v = (i,j) if i>=6 or letter & (1 << (i//3)) else (j,i)
            rows[u] |= 1 << v
    return rows


if __name__ == '__main__':
    from pathlib import Path
    from runpy import run_path
    cycles = run_path(str(Path(__file__).with_name("regular-completion-check.py")))["cycles"]
    word = [2,0,0,3,3,2]
    for mask in [84,245]:
        rows = realization(word,mask)
        total = cycles(rows)
        changes = {}
        for i in range(len(rows)):
            for j in range(i):
                flipped = rows.copy()
                flipped[i] ^= 1 << j
                flipped[j] ^= 1 << i
                changes[j,i] = cycles(flipped)-total
        print(mask,"total",total,"chain changes",changes[3,4],changes[4,5],
              "decreasing",sum(v<0 for v in changes.values()),"minimum",min(changes.values()))
    for n in range(11):
        for word in product((1,2),repeat=n):
            _,(_,_,same,crossed) = evaluate(word)
            assert same <= crossed
    print("binary linkage inequality checked for 2047 words through length ten")
    for k in range(12):
        s = 2**k
        delta,counts = evaluate([2]+[0]*k+[3]*k+[2])
        assert counts == (0,s*s+2*s,(s-1)**2,0)
        assert delta == 3*s*s-10*s+3
