"""Check the eleven-word obstruction for twenty complementary-line gauges."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from verify_dependence import IDENTITY as I, determinant, multiply, FIELD


def cross(A,B):
    d=FIELD[A&3][B>>6]^FIELD[(A>>4)&3][(B>>2)&3]
    x=FIELD[2][d]
    return x^FIELD[x][x]

def main():
    if not __debug__:raise RuntimeError("Enable assertions")
    S=[h for h in range(256) if determinant(h)==1]
    m={h:[multiply(h,A) for A in range(256)] for h in S}
    e=(0,I);gens=[(I,I),(0,45),(0,47)]
    def mul(x,y):return x[0]^m[x[1]][y[0]],m[x[1]][y[1]]
    for A,h in gens[:]:
        k=next(k for k in S if m[h][k]==I);gens.append((m[k][A],k))
    planes=sorted({tuple(sorted({A^m[h][A] for A in range(256)})) for h in S if h!=I and m[h][h]==I})
    words=json.loads((HERE/"canonical-sum.json").read_text())
    def counts(word):
        chain=Counter();v=e
        for ch in word*4:
            j="xadXAD".index(ch)
            w=mul(v,gens[j])
            if j%3==0:chain[v if j==0 else w]+=1 if j==0 else -1
            v=w
        assert v==e
        return chain
    for w in words:
        v=e
        for ch in w:v=mul(v,gens["xadXAD".index(ch)])
        assert mul(v,v)!=e and mul(mul(v,v),mul(v,v))==e
    ctarget=counts('x')
    chains=[counts(w) for w in words]
    for P,T in product(planes,repeat=2):
        if P==T:continue
        gauge={p^t:cross(p,t) for p,t in product(P,T)}
        def evaluate(chain):
            total=0; blocks=Counter()
            for (A,h),n in chain.items():
                weight=cross(A,h)^gauge[A]^gauge[A^h]
                rep=min(A^p for p in P)
                assert weight==cross(rep,h)^gauge[rep]^gauge[rep^h]
                if weight:
                    total+=n
                    if n%2:blocks[rep,h]+=1
            return (total-sum(k*(k-1) for k in blocks.values()))%4
        assert evaluate(ctarget)==2
        assert all(evaluate(c)%2==0 for c in chains)
        assert sum(map(evaluate,chains))%4==2
    print(len(words),"bad words sum to the target evaluation for all twenty canonical gauges.")


if __name__=="__main__":main()
