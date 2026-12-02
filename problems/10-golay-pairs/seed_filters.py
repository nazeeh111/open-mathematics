"""Recognize the modular languages of the published length-10, 20 and 26 seeds."""
from deflate import pair_from_quads
from filter_blocks import blocks_and_equivalence, columns, divide, gcd, golay
from low_degree import graph, verify_word

SEEDS = [
    (10, 5, "P P -P Q Q*"),
    (10, 5, "P Q -Q* P* Q"),
    (20, 5, "P Q Q P -P P Q* -P* -P* P"),
    (26, 13, "P P P Q -P P P -Q -P P -P Q Q*"),
]


def rows(width, spec):
    return [tuple(1 - 2*(word >> i & 1) for i in range(width))
            for word in pair_from_quads(spec.split())]


def check(width, prime, spec):
    x,y = rows(width,spec)
    golay(x,y)
    common = gcd(x,y,prime)
    other,rem = divide(x,common,prime)
    assert not rem
    for f in (common,other):
        w = tuple(c*pow(f[0],-1,prime) % prime for c in f)
        for root in range(1,prime):
            if root*root % prime != prime-1:
                continue
            automaton = graph(w,prime,root)
            blocks,checked = blocks_and_equivalence(automaton,width)
            u,v = columns(blocks,width)
            # Product with a known binary outer pair; reconstruct both sign rows
            # and check each integer lag independently of the polynomial proof.
            outer_width,_,outer_spec = next(s for s in SEEDS if s[1] == prime)
            outer_e,outer_f = rows(outer_width,outer_spec)
            outer_pairs = [(1,(1,),(1,)), (2,(1,1),(1,-1)),
                           (outer_width,outer_e,outer_f),
                           (outer_width,outer_e,tuple(reversed(outer_f)))]
            for m,e,h in outer_pairs:
                pair = [tuple(a*e[i]+b*h[i] for i in range(m) for a,b in zip(uc,vc))
                        for uc,vc in zip(u,v)]
                golay(*pair)
                verify_word(list(zip(*pair)), w,prime,root)
                aa,bb = pair
                assert len(aa)-len(gcd(aa,bb,prime)) == len(w)-1
                outer_degree = len(gcd(e,tuple(reversed(h)),prime))-1
                predicted = len(w)-1 if m%prime else width-1+width*outer_degree
                assert len(gcd(aa,tuple(reversed(bb)),prime))-1 == predicted
            print(width,prime,len(w)-1,root,checked,w,flush=True)


if __name__ == '__main__':
    for data in SEEDS:
        check(*data)
