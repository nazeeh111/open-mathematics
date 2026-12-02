"""Verify the small intersection certificates in the Bass–Serre quotient graph."""
from collections import Counter
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from verify_dependence import IDENTITY as I, determinant, multiply


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    sl = [h for h in range(256) if determinant(h)==1]
    matrices = {h: [multiply(h,v) for v in range(256)] for h in sl}

    def mul(x,y):
        a,h=x
        b,k=y
        return a^matrices[h][b],matrices[h][k]

    identity=(0,I)
    generators=((I,I),(0,45),(0,47))
    group=[identity];ids={identity:0}
    for x in group:
        for g in generators:
            y=mul(x,g)
            if y not in ids:
                ids[y]=len(group);group.append(y)
    assert len(group)==15360

    def endpoints(edge):
        start,k=divmod(edge,3);x=group[start]
        y=mul(x,generators[k])
        if k==0:
            return (0,start),(0,ids[y])
        coset=[start]
        while y!=x:
            coset.append(ids[y]);y=mul(y,generators[k])
        assert len(coset)==(3 if k==1 else 5)
        return (0,start),(k,min(coset))

    def cycle(edges):
        boundary=Counter(vertex for e in edges for vertex in endpoints(e))
        assert edges and all(n%2==0 for n in boundary.values())

    planes=sorted({tuple(sorted({a^matrices[h][a] for a in range(256)}-{0}))
                   for h in sl if h!=I and matrices[h][h]==I})
    assert len(planes)==5 and all(len(B)==15 for B in planes)
    cert=json.loads((HERE/"cycles.json").read_text())
    for edge in range(3):
        c,d=(set(x) for x in cert[str(edge)])
        cycle(c);cycle(d)
        assert c&d=={edge}
        for plane in planes:
            t=plane[0]
            td={3*ids[mul((t,I),group[e//3])]+e%3 for e in d}
            assert not c&td
    print("Verified all 15 edge/plane certificates. Polarization recovers each edge weight.")


if __name__=="__main__":
    main()
