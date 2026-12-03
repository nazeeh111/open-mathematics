"""Regenerate CubeCoverPorts.lean's finite witness table from the cube incidence list."""
from itertools import combinations, permutations, product
from pathlib import Path

EDGES = ([(0,i) for i in range(1,4)]
         + [(i,3+j) for i in range(1,4) for j in range(1,4) if i!=j]
         + [(3+j,7) for j in range(1,4)])
ORDER = list(range(3,12)) + [0,1,2]


def canonical(rows):
    # S3 permutes the cube directions. The two forbidden colors have no order.
    words = []
    for order in permutations(rows):
        for tails in product(*(permutations(row[1:]) for row in order)):
            names = {}
            words.append(tuple(names.setdefault(c,len(names))
                               for row,tail in zip(order,tails) for c in (row[0],*tail)))
    return min(words)


def representatives():
    reps = set()
    checked = 0
    for p in ((0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)):
        for f in product(*(combinations(sorted(set(range(6))-{a}),2) for a in p)):
            reps.add(canonical(tuple((a,*s) for a,s in zip(p,f))))
            checked += 1
    assert checked == 5000
    return sorted(reps)


def constraints():
    adj = [[] for _ in range(8)]
    for e,(u,v) in enumerate(EDGES):
        adj[u].append((e,v))
        adj[v].append((e,u))
    rules = set()
    for v,ns in enumerate(adj):
        for (i,_),(j,_) in combinations(ns,2):
            rules.add(((min(i,j),max(i,j)),))
            if 1<=v<=3 and i<3:
                rules.add(((j,12+i),))
    def walk(vs,es):
        if len(es)==4:
            i,j,k,l = es
            for a in ((i,12+i) if vs[0]==0 else (i,)):
                for d in ((l,12+l) if vs[-1]==0 else (l,)):
                    rules.add(tuple(sorted((tuple(sorted((a,k))),tuple(sorted((j,d)))))))
        else:
            for e,w in adj[vs[-1]]:
                if not es or es[-1]!=e:
                    walk(vs+[w],es+[e])
    for v in range(8):
        walk([v],[])
    activate = [[] for _ in ORDER]
    for rule in sorted(rules):
        activate[max(ORDER.index(i) for pair in rule for i in pair if i<12)].append(rule)
    return activate


def witness(profile,rules):
    colors = [0]*12 + list(profile[::3])
    domains = [range(6) for _ in EDGES]
    for j in range(3):
        allowed = sorted(set(range(6)) - set(profile[3*j:3*j+3]))
        domains[3+2*j] = domains[4+2*j] = allowed
    def search(k):
        if k==len(ORDER):
            return True
        for c in domains[ORDER[k]]:
            colors[ORDER[k]] = c
            if all(any(colors[i]!=colors[j] for i,j in rule) for rule in rules[k]) and search(k+1):
                return True
        return False
    assert search(0), profile
    return colors[:12]


def pack(word):
    return sum(c<<(3*i) for i,c in enumerate(word))


def main():
    reps = representatives()
    rules = constraints()
    entries = [(pack(p),pack(witness(p,rules))) for p in reps]
    chunks = [', '.join(f'({a},{b})' for a,b in entries[i:i+5]) for i in range(0,len(entries),5)]
    section = '/- BEGIN WITNESSES -/\ndef witnesses : List (Nat × Nat) := [\n  '+',\n  '.join(chunks)+'\n]\n/- END WITNESSES -/'
    path = Path(__file__).with_name('CubeCoverPorts.lean')
    old = path.read_text()
    a = old.index('/- BEGIN WITNESSES -/')
    b = old.index('/- END WITNESSES -/') + len('/- END WITNESSES -/')
    new = old[:a]+section+old[b:]
    if new!=old:
        path.write_text(new)
    print(len(reps),'representatives cover 5000 normalized prescriptions')


if __name__=='__main__':
    main()
