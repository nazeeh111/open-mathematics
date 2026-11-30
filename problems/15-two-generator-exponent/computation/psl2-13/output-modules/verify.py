"""Replay exported matrices on every positive Cayley edge; no H1 computation."""
import json
from pathlib import Path
from compute import identity,mm,Basis
ROOT=Path(__file__).resolve().parent


def multiply(x,y):
    a,b,c,d=x;e,f,g,h=y
    z=((a*e+b*g)%13,(a*f+b*h)%13,(c*e+d*g)%13,(c*f+d*h)%13)
    return min(z,tuple((-v)%13 for v in z))


def rank(a):
    basis=Basis(len(a[0]))
    for row in a:basis.insert(row)
    return len(basis.rows)


def main():
    data=json.loads((ROOT/'modules.json').read_text())
    presentation=json.loads((ROOT/'presentation.json').read_text())
    generators=presentation['generators'];g0=(1,0,0,1)
    for module in data['modules']:
        d=module['dimension'];images=module['generators'];one=identity(d)
        elements=[g0];values={g0:one};edges=0
        for g in elements:
            for t,s in enumerate(generators):
                h=multiply(g,s);new=mm(values[g],images[t])
                if h not in values:values[h]=new;elements.append(h)
                else:assert values[h]==new,(module['name'],g,s)
                edges+=1
        assert len(elements)==1092 and edges==2184
        inverse=[]
        for a in images:
            v=one
            for _ in range(12):v=mm(v,a)
            assert mm(v,a)==one
            inverse.append(v)
        for word in presentation['relators']:
            v=one
            for letter in word:v=mm(v,images[letter-1] if letter>0 else inverse[-letter-1])
            assert v==one
        n=[[(x-y)%13 for x,y in zip(row,unit)] for row,unit in zip(images[0],one)]
        v=one;ranks=[d]
        for _ in range(13):v=mm(v,n);ranks.append(rank(v))
        assert ranks==[max(d-k,0) for k in range(14)],(module['name'],ranks)
        norm=[[0]*d for _ in range(d)];v=one
        for _ in range(13):
            norm=[[(x+y)%13 for x,y in zip(row,other)] for row,other in zip(norm,v)]
            v=mm(v,images[0])
        assert norm==[[0]*d for _ in range(d)]
        print('%s: dimension %d; 2184 Cayley edges pass; one J%d; norm zero'%(module['name'],d,d))
    assert len(data['modules'])==12
    print('All twelve modules pass. Single-block extensions are nonsplit and indecomposable.')

if __name__=='__main__':main()
