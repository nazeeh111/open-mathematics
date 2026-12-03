"""Compare one-page scheduling and four-page search with independent enumeration."""
from itertools import combinations,permutations,product
from pathlib import Path
import json
from random import Random

from page_shell import cover_solve, model, page_closure, pair_support_test, relation, shell, solve
from strip_join import hinges, orders
from short_seam_runs import labels_of

FIVE = '0000011011100011001000'
TRIPLES = [
    (0,5,14,9,8,6,7,2,1,3,4,12,11,13,10),
    (0,5,6,14,9,8,7,2,3,4,1,12,13,11,10),
    (0,14,9,8,5,6,7,2,3,4,1,12,11,10,13),
    (0,5,14,6,9,8,7,2,3,4,1,12,11,10,13),
]


def verifies(order,rows,matchings):
    if sorted(order)!=list(range(len(rows))):
        return False
    rank = {v:i for i,v in enumerate(order)}
    if any(rows[b]>>a&1 for a,b in combinations(order,2)):
        return False
    for page in matchings:
        for (a,b),(c,d) in combinations(page,2):
            if rank[a]<rank[c]<rank[b]<rank[d] or rank[c]<rank[a]<rank[d]<rank[b]:
                return False
    return True


def proper_support():
    rows,pages = model(5,FIVE)
    assert solve(5,FIVE) is None
    for p,w in enumerate(TRIPLES):
        assert verifies(w,rows,[page for j,page in enumerate(pages) if j!=p])
        assert not verifies(w,rows,pages)
    data = json.loads(Path(__file__).with_name('page-support.json').read_text())
    rows,pages = model(6,data['labels'])
    target = data['relation']
    assert sum(r.bit_count() for r in target)==97
    assert all((r & ~s)==0 for r,s in zip(rows,target))
    for p,words in enumerate(data['orders']):
        assert all(verifies(w,target,[pages[p]]) for w in words)
        support = {pair for w in words for pair in combinations(w,2)}
        assert all(((a,b) in support)==(not(target[b]>>a&1)) for a,b in permutations(range(18),2))
    assert page_closure(6,data['labels'])==target
    assert solve(6,data['labels']) is None


def pair_counterexample():
    data = json.loads(Path(__file__).with_name('page-pair-support.json').read_text())
    labels,target,order = data['labels'],data['relation'],data['order']
    rows,pages = model(6,labels)
    assert verifies(order,target,[]) and all((a & ~b)==0 for a,b in zip(rows,target))
    assert page_closure(6,labels)==target
    assert solve(6,labels) is None
    assertions = list(combinations(order,2))
    for page,words in zip(pages,data['pages']):
        assert all(verifies(w,target,[page]) for w in words)
        realized = [set(combinations(w,2)) for w in words]
        masks = [sum(1<<i for i,s in enumerate(realized) if e in s) for e in assertions]
        assert all(x&y for x,y in combinations(masks,2))
    assert pair_support_test(6,labels)


def smaller_widths():
    # All locally valid labels are obtained by prescribing upper east hinges
    # and both seams, then solving each odd-parity face for the next east hinge.
    from closure import close,problem,witness
    square = list(hinges(2,2))
    for w in orders(2,2):
        bits = [int(w.index(a)>w.index(b)) ^ (sum(divmod(a,2))%2) for a,b,_ in square]
        assert sum(bits)%2==1
    for n in range(1,5):
        good = {labels_of(n,w) for w in orders(3,n)}
        negatives = 0
        for bits in product(range(2),repeat=3*n-1):
            east = [bits[:n-1]]
            seams = bits[n-1:2*n-1],bits[2*n-1:]
            for seam in seams:
                east.append([1^a^b^c for a,b,c in zip(east[-1],seam,seam[1:])])
            word = ''.join(str(east[a//n][a%n] if p<2 else seams[a//n][a%n])
                           for a,_,p in hinges(3,n))
            if word in good:
                continue
            rows,_ = model(n,word)
            if rows is None:
                continue
            negatives += 1
            arcs,pairs = problem(n,word)
            page_of = {(a,b):p for a,b,p in arcs}
            for omit in range(4):
                active = [xs for xs in pairs if page_of[xs[:2]]!=omit]
                if witness(n,arcs,active,close(n,arcs,active)) is None:
                    break
            else:
                raise AssertionError(word)
        assert negatives==(36 if n==4 else 0)


def checks():
    rng = Random(133)
    for n in range(2,8):
        candidates = list(permutations(range(n)))
        for _ in range(60):
            order = rng.sample(range(n),n)
            pairs = [(order[i],order[i+1]) for i in range(0,n-1,2) if rng.randrange(5)]
            dag = pairs+[e for e in combinations(range(n),2) if rng.randrange(6)==0]
            rows = relation(n,dag)
            answer = shell(rows,pairs)
            expected = rows is not None and any(verifies(w,rows,[pairs]) for w in candidates)
            assert (answer is not None)==expected
            if expected:
                assert verifies(answer,rows,[pairs])
    for n in range(1,4):
        good = {labels_of(n,w) for w in orders(3,n)}
        for raw in product('01',repeat=5*n-3):
            bits = ''.join(raw)
            order = solve(n,bits)
            assert (order is not None)==(bits in good)
            other = cover_solve(n,bits)
            assert (other is not None)==(bits in good)
            if other is not None:
                assert verifies(other,*model(n,bits))
            if order is not None:
                rows,pages = model(n,bits)
                assert verifies(order,rows,pages)
    smaller_widths()
    proper_support()
    pair_counterexample()
    print("Checked small posets, every raw grid through width three, and the three page obstructions.")


if __name__=='__main__':
    checks()
