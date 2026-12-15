#!/usr/bin/env python3
"""Reconstruct G. Du's mathematical witness from literals in the pinned Lean sources.

No Lean declarations are executed. DAG operations, row independence, elementary
factor geometry and cardinalities are checked locally. This is not a Lean audit.
"""
import argparse
import ast
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from verify import (ABC, DATA, Grammar, SEED, book_counts, check, check_ten, physical,
                    read, root_floor, ten_turn, ten_words)

PIN = '8c4eb007ceb146f6ef0273c01f67d755992d4402'
MODULES = ('BlockDAG', 'Seed5D', 'Exchange10D', 'Exchange10DData', 'SideCodes3to7',
           'SideCode8', 'SideCode9A', 'SideCode9B', 'SideCode9')


def load(root):
    pins = read(HERE/'sources.json')
    files = {}
    for name in MODULES:
        rel = f'du/lower-bound-lean/C9a/{name}.lean'
        content = (root/rel).read_bytes()
        check(sha256(content).hexdigest() == pins[rel], f'drift in {rel}')
        files[name] = content.decode()
    return files


def table(text, name):
    pos = re.search(r'def '+name+r' : [^\n]*?:=\s*', text).end()
    start = text.index('[', pos)
    depth = 0
    for j in range(start, len(text)):
        depth += (text[j] == '[') - (text[j] == ']')
        if not depth:
            return text[start:j+1]
    raise ValueError('incomplete literal '+name)


def decode(text):
    nodes, expected = [], []
    pattern = (r'noncomputable def node(\d+) : ColoredSys (\d+) :=\s*(.*?)\n'
               r'(?:private )?lemma node\1_cards :\s*(.*?) := by')
    for label, width, body, spec in re.findall(pattern, text, re.S):
        check(len(nodes) == int(label), 'node order')
        line = body.splitlines()[0]
        cards = re.findall(r'\(node'+label+r'\.reg (\d+)\)\.card = (\d+)', spec)
        check([int(a) for a,b in cards] == list(range(7)), 'node profile')
        expected.append([int(b) for a,b in cards])
        if line == 'baseSys':
            op = ('b',)
        elif line.startswith(('flipSys', 'prodSys')):
            op = (line[0], *map(int, re.findall(r'node(\d+)', line)))
        else:
            m = re.match(r'hSys node(\d+) node(\d+) node(\d+) ', line)
            i, x, j = map(int, m.groups())
            opts = body.splitlines()[1].strip()
            modes = []
            w = int(width) - nodes[j][0]
            for _ in range(2):
                own = f'(ownCode node{i}) (ownSep node{i})'
                side = f'sideCode{w}.code sideCode{w}.safeSub'
                if opts.startswith(own):
                    modes.append('own')
                    opts = opts[len(own):].strip()
                else:
                    check(opts.startswith(side), 'side operands')
                    modes.append('flat')
                    opts = opts[len(side):].strip()
            check(not opts, 'extra operands')
            op = ('h', i, j, x, *modes)
        nodes.append((int(width),op))
    triples = []
    for label, body in re.findall(r'def triple(\d+) : Finset .*? :=\s*([^\n]+)', text):
        row = [(int(a),int(b)) for a,b in re.findall(r'node(\d+)\.reg (\d+)', body)]
        check(int(label) == len(triples) and [nodes[t][0] for t,_ in row] == [8,16,11],
              'triple widths')
        triples.append(row)

    def rows(prefix, key):
        result = []
        for label, body in re.findall(r'def '+prefix+r'(\d+) : Finset .*? :=\s*([^\n]+)', text):
            check(int(label) == len(result), 'row order')
            result.append(list(map(int, re.findall(key+r'(\d+)', body))))
        return result

    templates = rows('tmpl','triple')
    final = rows('k4blk','tmpl')
    check((len(nodes),len(triples),len(templates),len(final)) == (106,47,8,49), 'shape')
    check(all(len(t)==4 for t in final), 'row length')
    body = re.search(r'def finalSet : Finset [^\n]+ := (.*)', text)[1]
    check(list(map(int,re.findall(r'k4blk(\d+)',body))) == list(range(49)), 'terminal list')
    total = int(re.search(r'def M_exact : ℕ := (\d+)', text)[1])
    return nodes, expected, triples, templates, final, total


def numeric(files):
    seed = files['Seed5D']
    fs = [tuple(x for part in ast.literal_eval(table(seed, 'regChunks'+str(k))) for x in part)
          for k in range(8)]
    for f in fs:
        physical(f)
    check(tuple(fs[:7]) == SEED, 'different seeds')
    data = files['Exchange10DData']
    pairs = ast.literal_eval(table(data, 's2boPairs'))
    base = {(ten_turn(x),ten_turn(y)) for i,j in pairs for x in fs[i] for y in fs[j]}
    drop = [v for part in ast.literal_eval(table(data,'dropChunks')) for v in part]
    add = [v for j in range(6) for v in ast.literal_eval(table(data,'addChunk'+str(j)))]
    check(len(drop)==len(add)==len(set(drop))==len(set(add))==272, 'exchange count')
    check(set(drop)<=base and not set(add)&base, 'exchange membership')
    ten = (base-set(drop))|set(add)
    check(ten == ten_words(), 'different ten-coordinate input')
    found = {'2':check_ten(ten)}
    sizes = {}
    branches = {}

    def emit(key):
        if isinstance(key,str):
            yield from branches[key]
        elif key == ():
            yield ()
        else:
            for val,tail in key:
                check(type(val) is int and 0<=val<8, 'label')
                for seq in emit(tail):
                    yield (val,*seq)

    for name in ('SideCodes3to7','SideCode8','SideCode9A','SideCode9B','SideCode9'):
        text = files[name]
        for var,length in re.findall(r'def (trie[0-9_b]+) : CodeTrie (\d+)', text):
            raw = re.sub(r'(trie[0-9_b]+)', r'"\1"', table(text,var))
            rows = list(emit(ast.literal_eval(raw)))
            check(all(len(row) == int(length) for row in rows), 'branch length')
            branches[var] = rows
            if var == 'trie'+length:
                sizes[length] = len(rows)
                found[length] = book_counts(fs,rows,int(length))
    expected = {k:(int(a),int(b)) for name in ('Exchange10D','SideCodes3to7','SideCode8','SideCode9')
                for k,a,b in re.findall(r'sideCode(\d)\.code\.card = (\d+) ∧ sideCode\1\.safeSub\.card = (\d+)',
                                        files[name])}
    check(found == expected and set(found) == set('23456789'), 'wrong numerical profiles')
    return found, sizes


class Assembly(Grammar):
    def __init__(self, sides, spec):
        self.sides = sides
        self.links = set()
        self.weights, self.widths, self.rows, self.leaves = [], [], [], {}
        self.neutral, self.odd, self.used = set(), set(), set()
        self.intern, self.plain = {}, {}
        self.apart = cache(self._apart)
        self.gadgets, self.ordinary = [], []
        self.rules = read(DATA/'rules.json')
        nodes, claims, groups, templates, final, total = spec
        for i, (width, ins) in enumerate(nodes):
            self.add_node(*ins)
            g = self.gadgets[-1]
            check(all(self.widths[g[c]] == 5*width for c in ABC), 'node width')
            check([self.weights[g[c]] for c in ABC] == claims[i], f'node {i} count')
        check(self.used == set(sides), 'unused side code')
        tri = [tuple(self.gadgets[i][ABC[c]] for i,c in group) for group in groups]
        acts = [self.union([tri[i] for i in block],(40,80,55)) for block in templates]
        self.final = [tuple(acts[i] for i in block) for block in final]
        self.root = self.union(self.final,(175,)*4)
        self.mass = self.weights[self.root]
        check(self.mass == total and self.widths[self.root] == 700, 'wrong population')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root',type=Path)
    cli.add_argument('--output',type=Path)
    args = cli.parse_args()
    files = load(args.root)
    sides, sizes = numeric(files)
    d = Assembly(sides, decode(files['BlockDAG']))
    report = dict(revision=PIN,dimension=700,M=str(d.mass),lower=root_floor(d.mass,700,40),
                  side_counts=sides,side_rows=sizes,nodes=106,triples=47,templates=8,
                  terminal_rows=len(d.final))
    check(report['lower']=='3.2588407947990178053791872645941782299736','root digits')
    for name in ('comparison','preceding','verified'):
        item = read(DATA/(name+'.json'))
        m = int(item['M'])
        a,b = d.mass**item['dimension'], m**700
        check(a>b if name=='comparison' else a<b, 'cross powers '+name)
    result = json.dumps(report,indent=2)+'\n'
    if args.output:
        args.output.write_text(result)
    else:
        check(read(DATA/'du.json')==json.loads(result), 'recorded result disagrees')
    print('PASS',report['lower'], 'and comparisons')


if __name__ == '__main__':
    main()
