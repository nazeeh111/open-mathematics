"""Verify nonlinear graph-basis codewords by exhaustive two-site Pauli images."""
from itertools import combinations, product

BINARY_GRAPH = 28838
TERNARY_DIRECTION = 366
REPRESENTATIVES = ((45,704),(13,99),(43,612),(3,649),(22,469),(62,81),(29,335),(48,28),(34,450))


def digits(value, p):
    return tuple(value // p**i % p for i in range(6))


def enc(word, p):
    return sum(v*p**i for i,v in enumerate(word))


def plus(a,b,p,scale=1):
    return tuple((x+scale*y)%p for x,y in zip(a,b))


def errors(graph, pair, p):
    labels=[]
    for shift in product(range(p),repeat=2):
        for phase in product(range(p),repeat=2):
            z=[sum(graph[i][j]*v for j,v in zip(pair,shift)) for i in range(6)]
            for j,v in zip(pair,phase):
                z[j]+=v
            labels.append(tuple(v%p for v in z))
    assert len(set(labels))==p**4
    return set(labels)


def graphs():
    b=[[0]*6 for _ in range(6)]
    t=[[0]*6 for _ in range(6)]
    for k,(i,j) in enumerate(combinations(range(6),2)):
        b[i][j]=b[j][i]=(BINARY_GRAPH>>k)&1
        t[i][j]=t[j][i]=int(j==i+1 or (i,j)==(0,5))
    return b,t


def main():
    b,t=graphs()
    words=[(digits(a,2),plus(digits(z,3),digits(TERNARY_DIRECTION,3),3,k))
           for a,z in REPRESENTATIVES for k in range(3)]
    assert len(set(words))==len(words)==27
    for pair in combinations(range(6),2):
        binary,ternary=errors(b,pair,2),errors(t,pair,3)
        for (a,z),(a2,z2) in combinations(words,2):
            assert plus(a,a2,2) not in binary or plus(z,z2,3,-1) not in ternary
    for field,index in ((2,0),(3,1)):
        scalar_characters = [
            v for v in product(range(field), repeat=6)
            if len({sum(x*y for x,y in zip(v,w[index])) % field for w in words})==1
        ]
        assert scalar_characters==[(0,)*6]
    print(f'{len(words)} orthogonal words; all 15 two-site error systems pass; '
          'the scalar Pauli subgroup is trivial modulo phases.')


if __name__=='__main__':
    main()
