"""Cross-check the two encodings of the boundary-cover calculation.

This script is not a dependency of the Lean proof. It reads the gate lists
and evaluates the transitions using the script in the same directory.
"""
import ast
from itertools import product
from pathlib import Path
import re

import profiles as p


def check():
    src = Path(__file__).with_name('RadiusTwo.lean').read_text()
    menu = tuple(p.alphabet(5))+('',)
    words = {1 << i: w for i,w in enumerate(menu)}
    def mask(items):
        return sum(1 << menu.index(w) for w in items)

    def table(name):
        pat = rf'def {name} : List Gate := \[(.*?)\]\ndef {name}Labels : Labels := ⟨(.*?)⟩'
        match = re.search(pat, src, re.S)
        assert match, name
        rows = [tuple(map(int, line.split(','))) for line in re.findall(r'⟨(.*?)⟩', match[1])]
        raw = ast.literal_eval('['+match[2]+']')
        labels = tuple(''.join(chr(65+i) for i in row) for row in raw)
        ext = ''.join(sorted(x for row in labels for x in row if x < 'F'))
        assert ext == 'ABCDE'[:len(ext)] and 3 <= len(ext) <= 5
        for row in rows:
            assert len(row) == len(labels)+1
            assert all((u == 0) == (v == '') for u,v in zip(row,labels))
            labels_used = tuple((v,words[u]) for u,v in zip(row,labels) if u)
            assert p.atomic(ext,labels_used) == words[row[-1]]
        assert len(rows) == len(set(rows))
        return rows

    names = 'one series attach combine ear leftTurn rightTurn finalRed marked'.split()
    gates = {n:table(n) for n in names}
    print('Checked',sum(map(len,gates.values())),'distinct local rows across',len(gates),'tables.')

    def glue(name,*sets):
        assert 2<=len(sets)<=4
        return frozenset(words[row[-1]] for row in gates[name]
                         if all(words[v] in q for v,q in zip(row,sets))
                         and not any(row[len(sets):-1]))

    def columns(S,T):
        if S==T==p.ONE:
            return p.FULL
        return glue('series',S,T)

    snippet = src.split('def known : List (Nat × Profile) :=')[1].split(']')[0]
    records = [tuple(map(int,z)) for z in re.findall(
        r'\((\d+), ⟨(\d+), (\d+), (\d+)⟩\)',snippet)]
    assert len(set(records)) == len(records) == 22
    # Unlike the intermediate Python state, the Lean record stores
    # each right-hand auxiliary mask in its actual coordinates.
    def record(Y):
        return Y.width,mask(Y.profile),mask(Y.left),mask(p.reflected(Y.right))

    assert glue('one',p.TRIANGLE,p.TRIANGLE)==p.ONE
    assert glue('marked',p.FULL,p.TRIANGLE)==p.TRIANGLE
    for a,b in product(p.SIDE[1:],repeat=2):
        assert columns(a,b)==p.chain(a,b)==p.FULL
    U=[p.L]
    count=0
    ear=glue('ear',p.TRIANGLE,p.FULL)
    for i,Y in enumerate(U):
        for Z in U[:i+1]:
            for I,J in [(Y,Z)] if Y==Z else [(Y,Z),(Z,Y)]:
                for S in p.SIDE:
                    if I==p.L==J and S==p.EMPTY:
                        continue
                    count+=1
                    V=p.combine(I,S,J)
                    value=glue('combine',I.profile,S,J.profile,p.TRIANGLE)
                    if I==p.L==J and S==p.ONE:
                        value |= ear
                    if I==p.L and S==p.EMPTY:
                        value |= J.left
                    if J==p.L and S==p.EMPTY:
                        value |= p.reflected(I.right)
                    assert value==V.profile
                    if I==p.L:
                        assert glue('leftTurn',S,J.profile,p.FULL)==V.left
                    if J==p.L:
                        assert glue('rightTurn',S,I.profile,p.FULL)==p.reflected(V.right)
                    if V not in U:
                        U.append(V)
    assert count==1451
    assert set(map(record,U))==set(records)
    print('The',count,'compositions generate exactly the',len(records),'listed records.')
    closes=ends=0
    for Y in U:
        for a,S in enumerate(p.SIDE):
            if a+Y.width:
                result=glue('attach',S,Y.profile,p.TRIANGLE)
                assert result==p.close(S,Y)==(p.FULL if a+Y.width>=2 else p.ONE)
                closes+=1
            for b,T in enumerate(p.SIDE):
                if a+b+Y.width:
                    result=glue('finalRed',S,Y.profile,T)
                    assert result==p.end_bands(S,Y,T)
                    assert mask(result) & 126
                    ends+=1
    print('Checked',closes,'nonempty closures and',ends,'red ends.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
