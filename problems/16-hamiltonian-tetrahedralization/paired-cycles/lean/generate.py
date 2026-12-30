#!/usr/bin/env python3
"""Generate ordinary Lean proofs from the two small fan tables.

The output does not call Python. The hints below simply select an economical
set of packet coordinates to try. Lean checks every branch and route.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent

# Each row is a sorted five-set followed by three positions in its packet.
# There are 21 five-sets for m=7, each with ten possible projections.
TRIPLES = """\
01234 012
01234 024
01234 234
01236 013
01245 012
01245 024
01246 012
01256 012
01256 024
01256 124
01345 023
01346 023
01456 012
01456 023
02345 034
03456 034
03456 134
12345 024
23456 024""".splitlines()


def rotation(m, i, j):
    four = [(i+t) % m for t in (0, 1, j, j+1)]
    parity = sum(a > b for a, b in combinations(four, 2)) % 2
    return "".join(map(str, sorted(four))), (-1 if parity else 1)


def fans(m):
    for i in range(m):
        for s in (-1, 1):
            terms = [rotation(m, i, j) for j in range(m-2, 1, -1)]
            yield i, s, [(q, sign*s) for q, sign in terms]


def packets(m):
    if m == 7:
        for row in TRIPLES:
            five, projection = row.split()
            qs = ["".join(q) for q in combinations(five, 4)]
            for s in (-1, 1):
                terms = [(qs[int(j)], sign*s)
                         for j, sign in zip(projection, (1, -1, 1))]
                yield five, projection, terms


def as_table(records, m):
    indexed = {tuple(map(tuple, r)): path for r, path in records if len(r)==m-3}
    return [(i,s,req,indexed[tuple(sorted(req))]) for i,s,req in fans(m)]


def literal(s):
    return "true" if s > 0 else "false"


def qword(word):
    return " ".join(word)


def tag(i,s):
    return str(i)+("P" if s==1 else "N")


def certify_route(m, i, sign, pattern, path):
    """Determine each outgoing edge and the projection from the fan proof."""
    name = "tour"+tag(i, sign)
    assert sorted(q for q in path if q[0].isdigit()) == sorted(dict(pattern))
    cells = []
    arguments = []
    sites = []
    for q,r in zip(path, path[1:]+path[:1]):
        via = 0
        shared = set(q)&set(r)
        if len(shared)!=3:
            assert {q[0],r[0]} == {"A","B"}
            side, = [j for j in range(m) if shared=={str(j), str((j+1)%m)}]
            via = side+1
            sites.append(side)
        if q[0].isdigit():
            assert not via
            j, = [j for j, (u,v) in enumerate(pattern) if u==q]
            s = pattern[j][1]
            hyp = 'h'+'.2'*(j+1)+'.1'
            arguments.append(hyp if sign==s else 'undo '+hyp)
            cells.append(f'R {qword(q)} {literal(s)}')
        else:
            cells.append(f'{qword(q)} {via}')
    assert sorted(sites)==list(range(m))
    grouped = [", ".join(cells[k:k+4]) for k in range(0,len(cells),4)]
    out = [f'private def {name} : List Cell := [',
           '  '+',\n  '.join(grouped)+']', '',
           f'private theorem {name}_ok : check {m} {name} = true := by decide +kernel', '']
    branch = (f'  | {i}, {literal(sign)}, h =>\n'
              f'      ⟨{name}, {name}_ok, '+', '.join(arguments)+', trivial⟩')
    return out, branch


def split_tree(m):
    """Branch on a sign, stopping at a complete fan or a forbidden triple."""
    leaves = []
    for i, s, pattern in fans(m):
        args = [("congrArg Bool.not " if v!=s else "")+f"h{q}" for q,v in pattern]
        leaf = f"⟨{i}, {literal(s)}, by decide, "+", ".join(args)+", trivial⟩"
        leaves.append((pattern, leaf))
    for five, projection, triple in packets(m):
        args = " ".join("h"+q for q,s in triple)
        leaf = f"conflict p{five}_{projection} {args}"
        leaves.append((triple,leaf))
    stats = Counter()

    def cover(active, prefix):
        for remaining, proof in active:
            if not remaining:
                stats['conflict' if proof.startswith('conflict') else 'fan'] += 1
                return [prefix+proof]
        if not active:
            raise ValueError('Uncovered partial assignment')
        stats['branch'] += 1
        # Prefer a short term and then a frequent sign. Break ties by label.
        score = Counter()
        for term,proof in active:
            for quad,s in term:
                score[quad] += 32**(4-len(term))
        q = max(sorted(score), key=score.get)
        out = [prefix+f'branch (w {qword(q)})']
        for s in (-1,1):
            reduced = [([(k,v) for k,v in term if k!=q],proof) for term,proof in active
                       if (q,-s) not in term]
            body = cover(reduced,prefix+'    ')
            variable = ("h" if any("h"+q in line for line in body) else "_h")+q
            out += [prefix+f'  (fun {variable} =>'] + body
            out[-1]+=')'
        return out

    tree = cover(leaves,'  ')
    print(m, 'sites',dict(stats))
    return tree


def module(m, table):
    leaves = []
    lines = ['import PairedCycleDefs', '',
             '/- Generated by generate.py from fan-routes.json. -/',
             'namespace PairedCycles', '',
             'set_option maxHeartbeats 12000000',
             'set_option maxRecDepth 16000','',
             f'namespace Rim{m}', '']
    for i,sign,pattern,path in table:
        cells, branch = certify_route(m, i, sign, pattern, path)
        lines += cells
        leaves.append(branch)
    lines += [f'end Rim{m}', f'open Rim{m}', '',
        '/-- Every uniform fan of this size gives a certified cycle. -/',
        f'theorem realize{m} (w : Word) : ∀ i s, Fan {m} w i s → Solution {m} w']
    lines += leaves
    lines += [f'  | i+{m}, _, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left {m} i) h.1)', '']
    args = '(w : Word)' + (' (h : Packet 7 w)' if m==7 else '')
    proof = split_tree(m)
    lines += ['/-- Coverage of all words'+(' obeying the packet condition' if m==7 else '')+'. -/',
              f'theorem fan{m} {args} : UniformFan {m} w :=']
    if m==7:
        for five, proj in sorted({(five,proj) for five,proj,_ in packets(m)}):
            if not any('p'+five+'_'+proj in row for row in proof):
                continue
            lines += [f'  have p{five}_{proj} :=',
                f'    (h {qword(five)}'+' (by decide)'*5+f').p{proj}']
    lines += proof
    lines += ['', '/-- A packet-consistent word has a uniform fan and a cycle.',
              'At five sites even the packet restriction is unnecessary. -/',
              f'theorem paired{m} {args} : Result {m} w := by',
              f'  have f := fan{m} w'+(' h' if m==7 else ''),
              '  refine ⟨f, ?_⟩', '  obtain ⟨i, s, signs⟩ := f',
              f'  exact realize{m} w i s signs', '', 'end PairedCycles', '']
    return '\n'.join(lines)


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--check',action='store_true',help='verify generated files without writing')
    cli.add_argument('--from-search', type=Path,
                     help='compare the small tables with win5.3.json and win7.5.json')
    args=cli.parse_args()
    stored=json.loads((HERE/'fan-routes.json').read_text())
    for m in [5,7]:
        table=as_table(stored[str(m)],m)
        assert len(table)==len(stored[str(m)])==2*m
        if args.from_search:
            original=json.loads((args.from_search/f'win{m}.{m-2}.json').read_text())
            assert as_table(original,m)==table
        contents=module(m,table)
        path=HERE/f'PairedCycle{m}.lean'
        if args.check:
            if contents!=path.read_text():
                raise SystemExit(f'Stale generated file {path.name}')
        else:
            path.write_text(contents)


if __name__=='__main__':
    main()
