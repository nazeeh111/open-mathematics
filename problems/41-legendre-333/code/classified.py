"""Check the 111 templates and the graph and axis inputs against the joins."""
from collections import Counter
from itertools import product
import json

from mixed import DIR,SUMS,orbits
from lift import check,demand,project
from six37 import records

GOALS=[(SUMS[0],(-5,3,3)), (SUMS[1],SUMS[2]), (SUMS[1],(-7,-5,13)),
       (SUMS[2],SUMS[1]), (SUMS[3],(-5,1,5)), (SUMS[4],(-11,-5,17))]


def blocks(name):
    sets=[]
    for line in (DIR/name).read_text().splitlines(keepends=True):
        if line.startswith('case '):
            demand(line.split()==['case',str(len(sets))])
            sets.append([])
        else:sets[-1].append(line)
    return [''.join(s)for s in sets]


def decode(word):
    demand(len(word)==39 and set(word)<={'0','1','2','3'})
    inds=[12]*37
    for j in range(36):inds[pow(2,j,37)]=j%12
    return [2*int(word[3*inds[i%37]+i%3])-3 for i in range(111)]


def encode(row):
    return ''.join(str((x+3)//2)for t in (row[:6]+row) for x in t)


def proj37(u):
    a=project(u,37)
    return ''.join(str((a[i]+9)//2) for i in [0]+[pow(2,j,37)for j in range(12)])


def triple_test():
    triples={}
    for t in product(range(-21,22,2),repeat=3):
        if list(t)==sorted(t) and sum(t)==1 and sum(a*a for a in t)<=443:
            triples[t]=sum(a*a for a in t)
    a={(x,y)for x,e in triples.items() if all(z%12 in (1,3,9,11)for z in x)
       for y,f in triples.items()if e+f==446}
    demand(a=={(tuple(sorted(x)),y)for x,y in GOALS})


def axis():
    labels=json.loads((DIR/'six.json').read_text())
    pairs=[(encode(u),encode(v))for u,v in labels]
    text=''.join(f'{i} {s}\n'for i,s in enumerate(sum(pairs,())))
    demand(text==(DIR/'axis6-input.txt').read_text())
    return pairs


def rotate(s,k):
    return s[k*3:36]+s[:k*3]+s[36:]


def verify():
    triple_test()
    orbits()
    both=axis()
    tb=blocks('mixed-join.txt')
    demand(len(tb)==6)
    table=[]
    for j,data in enumerate(tb):
        seq=[]
        coeff=Counter()
        out=[]
        for line in data.splitlines():
            label,p,q,*r=line.split()
            if label=='row':
                demand(len(r)==7)
                seq.append((p,q))
                out.extend([(p,q)]*int(r[6]))
                coeff.update(dict(enumerate(map(int,r))))
                continue
            demand(label=='pair' and not r)
            a,b=decode(p),decode(q)
            check(a,b)
            demand([tuple(project(x,3))for x in (a,b)]==list(GOALS[j]))
            demand(p[:18]==p[18:36])
        pairs=[tuple(v.split()[1:])for v in data.splitlines() if v.startswith('pair ')]
        demand(seq==records() and len(out)==len(pairs)==len(set(pairs)))
        for (p,q),(x,y) in zip(pairs,out):
            demand(proj37(decode(p))=='5'+x+x and proj37(decode(q))==y)
        table.append(set(pairs))
        print('join',j,*(coeff[i]for i in range(7)))
    inp=[tuple(s.split())for s in (DIR/'graph6-input.txt').read_text().splitlines()]
    demand(len(inp)==len(set(inp))==22 and set(inp)==table[0])
    demand(all(all(b[i+1]==b[i+2] for i in range(0,39,3))for a,b in inp))
    demand([len(x)for x in table]==[22,27,0,27,0,0])
    ab={(rotate(u,k),rotate(v,k))for u,v in both for k in (1,3,5)}
    ba={(rotate(v,k),rotate(u,k))for u,v in both for k in (0,2,4)}
    demand(ab==table[1] and ba==table[3])


def replay(cache):
    pairs=DIR/'six-three.pairs'
    for i,x in enumerate(blocks('mixed-join.txt')):
        cache.job(f'sixthree-{i}',[cache.compile('sixthree'),i],stdin=pairs,out=x.encode())


if __name__=="__main__":
    verify()
