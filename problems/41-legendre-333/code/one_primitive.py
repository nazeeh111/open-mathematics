"""Primitive ideal tests on every sign that passed the first norm obstructions."""
from collections import Counter
from functools import cache
from pathlib import Path
import json
import one_cases as cases
import one_divisors as div
import one_places as t
import one_finish as end
import one_controls as controls
import one_screen as screen

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=cases.E
BOOK='d833addb434743a3997f6ba195c1bbc299bd7555d0b854bf00a965ce908148bd'
TABLE=[
 [1,1,88677,23,0,0,0],
 [73,1,141753,9404,828,65,4],
 [260,1,95006,242,2,0,0],
 [154,2,0,19,0,0,0],
 [179,2,0,92,0,0,0],
 [253,2,0,1,0,0,0],
 [47,3,0,0,17,0,0],
 [149,3,0,0,1,0,0],
 [211,3,0,0,1,0,0],
 [223,3,0,0,1,0,0]]


def paper():
    p=E.parent/'paper/one-primitive.tex'
    if not p.exists():p=E.parent.parent/'one-primitive.tex'
    return p.read_text().splitlines()


@cache
def book():
    b=(E/'one-primitive.json').read_bytes()
    assert div.sha(b)==BOOK
    return json.loads(b)


@cache
def vectors():
    raw=(E/'one-vectors-high.json').read_bytes()
    assert div.sha(raw)==book()['vectors']
    return json.loads(raw)


def entry(k,c,ps,kind,decision):
    return [k,c,kind,decision,sorted([p%333,f,e]for p,e,f in ps)]


def counts(rows):
    kinds=Counter()
    stages=Counter()
    primes=Counter()
    for k,c,kind,last,ps in rows:
        kinds[kind]+=1
        stages[last]+=1
        primes.update(map(tuple,ps))
    assert sorted((k,c)for k,c,*_ in rows)==sorted({(k,c)for k,c,*_ in rows})
    return [dict(kinds),dict(stages),sorted([*k,v]for k,v in primes.items()),
            div.sha(div.encoded(sorted(rows)))]


def inventory(groups):
    assert sorted(groups)==list(cases.NAMES)
    kinds=Counter()
    stages=Counter()
    primes=Counter()
    for n in cases.NAMES:
        initial,final,powers,digest=groups[n]
        assert sum(initial.values())==sum(final.values())==div.book()[n][0]['weak']
        assert initial.get('rank',0)==final.get('rank',0) and len(digest)==64
        kinds.update(initial)
        stages.update(final)
        for a,b,e,v in powers:primes[a,b,e]+=v
    assert kinds.keys()<={'rank','u','v','uv','ext'}
    assert sum(kinds.values())==228960
    assert primes==Counter({(a,b,e):v for a,b,*counts in TABLE
                             for e,v in enumerate(counts,1)if v})
    return kinds,stages


def verify():
    info=book()
    kinds,stages=inventory(info['groups'])
    assert kinds==Counter(rank=209672,u=1106,v=17080,uv=1082,ext=20)
    assert stages=={'rank':209672,'joined':17882,'primitive19':1178,'Jacobi2':151,
                    'Jacobi1':34,'special':20,'phase':16,'Jacobi2+primitive19':5,
                    'Jacobi1+Jacobi2':1,'phase+primitive19':1}
    lines=paper()
    for j,row in enumerate(TABLE):
        text='&'.join(map(str,row))+('\\\\'if j<len(TABLE)-1 else '')
        assert lines.count(text)==1
    assert info['support']==div.sha((E/'one-lower.txt').read_bytes())
    assert info['jacobi']==div.sha((E/'one-jacobi.txt').read_bytes())
    controls.verify(vectors())
    print('Primitive ideal ledger',dict(kinds),dict(stages),flush=True)


@cache
def stamp():
    sources=(t,cases,div,screen,end,t.quad,t.sym,end.aux,end.lower,
             end.lower.ray,end.aux.cyc,t.factors,controls)
    return [BOOK,div.sha(Path(__file__).read_bytes()),
            *[div.sha(Path(m.__file__).read_bytes())for m in sources],
            div.sha((E/'pure-37.json').read_bytes()),cases.BOOK,screen.BOOK]


class Check:
    def __init__(self,folder,name,words,alternatives,data,low,log):
        self.folder=folder
        self.name=name
        self.words=words
        self.alternatives=alternatives
        self.moving=t.stage(name,data)
        self.low=low
        self.log=log
        self.rows=[]

    def run(self,rows,lines):
        result=[]
        for raw,line in zip(rows,lines,strict=True):
            (k,c,g,w,q,weak),primes=div.parse(raw,line)
            if not weak:continue
            word=self.words[k]
            assert g==word[2]
            opts=self.alternatives[word[:2]]
            moving=word[:2]in self.moving
            info=t.initial(word,c,w,q,weak,opts,moving,self.low)
            kind='ext' if info[2] else info[0] or 'rank'
            value=end.finish(word,c,w,q,opts,moving,self.low,info,self.log)
            result.append(entry(k,c,weak,kind,value))
        return result

    def __call__(self,i,rows,lines,key,part):
        f=self.folder/f'{self.name}-{i}.json'
        v=div.receipt(f,[stamp(),key],lambda:self.run(rows,lines))
        assert len(v)==part.get('weak',0)
        self.rows.extend(v)

    def done(self):
        summary=counts(self.rows)
        assert summary==book()['groups'][self.name]
        print('Checked primitive ideals',self.name,*summary[:2],flush=True)


def replay(state):
    d=state.folder/'one-primitive'
    d.mkdir(exist_ok=True)
    low=t.lower_table(cases.read())
    log=end.lower.vector_table(screen.vectors()+vectors())
    def more(name,words,choices,data):
        return Check(d,name,words,choices,data,low,log)
    div.replay(state,more)


if __name__=='__main__':verify()
