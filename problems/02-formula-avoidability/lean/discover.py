"""Construct hints for the Lean checker using exact finite marked windows.
The executable proof uses only checked Lean data. No Python code is in the
trusted basis. Run in the lean folder to rebuild the data modules.
"""

from generate_profiles import SOURCE, BINARY, source_table, get_profiles
from generate_boards import tape
from collections import defaultdict
from pathlib import Path
from dataclasses import dataclass

VARS = "ABCD"
SLOTS = "@#$%&*?!"
MARKS = "abcde"
ROOT = "ABCDADC.CDADCBA"


class Model:
    def __init__(self, m, width, power):
        self.m = m
        self.width = width
        self.atoms = tape(m, power)
        self.k = len(self.atoms)
        self.payload = {}
        self.log = {}
        self.events = {}
        full = (1 << (self.k+1))-1
        self.events[""] = (0, full)
        for i in range(5):
            self.events[str(i)] = (1, sum(
                1 << j for j, t in enumerate(self.atoms) if t[1] == str(i)))
            self.events[MARKS[i]] = (len(m[i]), sum(
                1 << j for j, t in enumerate(self.atoms) if t[2] and t[0] == str(i)))
        cold, left, right, _ = get_profiles(m, width, source_table(width)[1])
        starts = [u+c for c in MARKS for u in left if self.possible(u+c)]
        ends = [c+u for c in MARKS for u in right if self.possible(c+u)]
        self.base = [cold, starts, ends]
        self.requests = {}

    def piece(self, s):
        if s not in self.events:
            n, a = self.piece(s[:-1])
            m, b = self.events[s[-1]]
            self.events[s] = (n+m, a & (b >> n))
        return self.events[s]

    def possible(self, s):
        return bool(self.piece(s)[1])

    def raw(self, s):
        return "".join(self.m[MARKS.index(c)] if c in MARKS else c for c in s)

    def domain(self, g):
        if g in self.requests:
            return self.requests[g]
        if g == '!':
            return [[''], [], []]
        if g == '*':
            return self.base

        def good(j, u):
            w = self.raw(u)
            if g == '1':
                return len(w) == 1
            a, b = g[1:]
            if g.startswith('+'):
                return (j == 2 or w[0] == a) and (j == 1 or w[-1] == b)
            assert g.startswith('?')
            for l,r in ((a,b),(str(1-int(a)),str(1-int(b)))):
                if not self.possible((l if j != 2 else '')+u+(r if j != 1 else '')):
                    return False
            return True

        dom = [[u for u in choices if good(j,u)]
               for j, choices in enumerate(self.base)]
        self.requests[g] = dom
        return dom

    def answer(self, s, prev, nxt):
        label = (s,prev,nxt)
        if label in self.log:
            return self.log[label]
        left = self.events[s[0]][0] if prev else 0
        right = self.events[s[-1]][0] if nxt else 0
        length, mask = self.piece(s)
        assert mask and length <= (100 if self.m == BINARY else 44)
        assert left + right <= length
        bits = mask
        words = set()
        while bits:
            first = bits & -bits
            i = first.bit_length() - 1
            bits ^= first
            region = self.atoms[i+left:i+length-right]
            word = "".join(u[0] for j,u in enumerate(region)
                           if (not j and not left) or u[2])
            words.add(word)
        key = left,right,length,mask
        answers = tuple(sorted(words))
        value = left,length-left-right,answers
        assert self.payload.setdefault(key,value) == value
        self.log[label] = answers
        return answers

    def support(self, skip, width, words):
        board = self.atoms
        first = sum(1 << p for p,a in enumerate(board) if a[2])
        other = (1<<len(board))-1-first
        parents = [sum(1 << p for p,a in enumerate(board) if int(a[0]) == x)
                   for x in range(5)]
        result = 0
        full = (1 << (len(board)+1))-1
        for w in words:
            u = []
            for c in w:
                u.extend((c,v,j==0) for j,v in enumerate(self.m[int(c)]))
            if skip:
                u = u[:width]
            elif width:
                u = u[-width:]
            else:
                u = []
            assert len(u) == width
            assert w == "".join(x for j,(x,_,cut) in enumerate(u)
                                  if cut or (not j and not skip))
            bits = full >> width
            for j,(x,_,cut) in enumerate(u):
                bits &= (first if cut else other) >> j
                if cut or (not j and not skip):
                    bits &= parents[int(x)] >> j
            result |= bits
        return result >> skip


@dataclass(frozen=True)
class Case:
    pattern: str
    guards: tuple


def initial(mode):
    if mode == "1":
        return Case(ROOT,("1","*","*","*"))
    if mode == "2":
        return Case(ROOT,("*","*","1","*"))
    if mode == "S":
        return Case("AA",("*","!","!","!"))
    assert mode.startswith('3')
    a,c = mode[1:]
    return Case(ROOT,("+"+str(1-int(c))+a,"?"+a+c,
                      "+"+c+str(1-int(a)),"?"+a+c))


def square(s):
    for length in range(1,len(s)//2+1):
        for i in range(len(s)+1-2*length):
            if s[i:i+length] == s[i+length:i+2*length]:
                return i,length
    return None


def normalize(case):
    p,g = case.pattern,list(case.guards)
    sq = square(p)
    if sq:
        i,k = sq
        return initial("S"),(p[i:i+k],)
    subs = list(VARS)
    for i,v in enumerate(VARS):
        if g[i] == "!":
            continue
        for delta in (-1,1):
            while True:
                j = p.index(v)+delta
                if j<0 or j>=len(p) or p[j] not in "01234":
                    break
                c = p[j]
                target = c+v if delta<0 else v+c
                if p.count(target)!=p.count(v):
                    break
                p = p.replace(target,v)
                if delta < 0:
                    g[i] = "+"+c+g[i][2]
                    subs[i] = c+subs[i]
                else:
                    g[i] = g[i][:2]+c
                    subs[i] += c
    return Case(p,tuple(g)),tuple(subs)

class Trial:
    def __init__(self, m, state, mask):
        def live(i):
            return bool(mask & (1 << i))

        self.m = m
        self.slots = []
        for i,g in enumerate(state.guards):
            cold,left,right = m.domain(g)
            self.slots.extend([left,right] if live(i) else [cold,['']])
        self.start = sum(1 << j for j,d in enumerate(self.slots) if len(d)==1)
        self.possible = all(self.slots)
        if not self.possible:
            return
        self.values = [d[0] for d in self.slots]
        self.pieces = [[m.piece(s) for s in d] for d in self.slots]

        def slot(c):
            if c not in VARS:
                return c
            i = VARS.index(c)
            return SLOTS[2*i] + ("|"+SLOTS[2*i+1] if live(i) else "")

        self.rows = []
        self.gaps = []
        for p in state.pattern.split('.'):
            s = "".join(slot(c) for c in p).split('|')
            row = [c for c in p if c in VARS and live(VARS.index(c))]
            assert len(s)==len(row)+1
            self.rows.append((s,row))
            self.gaps.extend(s)
        for g in self.gaps:
            if all(c not in SLOTS or self.start & (1<<SLOTS.index(c)) for c in g):
                if not m.possible(self.literal(g)):
                    self.possible = False
                    return

    def literal(self, piece):
        return "".join(self.values[SLOTS.index(c)] if c in SLOTS else c for c in piece)

    def relevant(self, known, i):
        out = []
        for g in self.gaps:
            start = 0
            for j,c in enumerate(g+" "):
                if c==" " or (c in SLOTS and not known & (1 << SLOTS.index(c))):
                    t = g[start:j]
                    if SLOTS[i] in t:
                        out.append(t)
                    start = j+1
        return out

    def schedule(self):
        seq = []
        known = self.start
        while known != 255:
            def score(i):
                s = len(self.slots[i])
                for w in sorted(set(self.relevant(known | (1<<i),i))):
                    s /= 1+1.4*min(len(w)-1,2)
                return s
            i = min((i for i in range(8) if not known & (1<<i)), key=score)
            seq.append(i)
            known |= 1<<i
        return seq

    def candidates(self, seq):
        active = [p[0] for p in self.pieces]
        plan = []
        known = self.start
        for i in seq:
            assert not known & (1<<i)
            known |= 1<<i
            tests = []
            for g in self.relevant(known, i):
                tests.append(tuple(SLOTS.index(t) if t in SLOTS else self.m.piece(t)
                                   for t in g))
            plan.append((i,tests))
        assert known == 255

        def possible(test):
            width = 0
            bits = -1
            for t in test:
                n,b = active[t] if isinstance(t,int) else t
                bits &= b >> width
                if not bits:
                    return False
                width += n
            return True

        def search(depth):
            if depth == len(plan):
                yield from self.output()
                return
            i,tests = plan[depth]
            for j,x in enumerate(self.pieces[i]):
                active[i] = x
                if all(possible(u) for u in tests):
                    self.values[i] = self.slots[i][j]
                    yield from search(depth+1)

        yield from search(0)

    def output(self):
        g = []
        for i in range(4):
            l,r = self.values[2*i:2*i+2]
            if not r:
                g.append('!')
            else:
                g.append("+"+str(MARKS.index(l[-1]))+str(MARKS.index(r[0])))
        dest = ['']
        for j,(s,row) in enumerate(self.rows):
            if not row:
                raise ValueError("all-literal solution", self.values)
            if j:
                dest = [a+'.' for a in dest]
            for k,u in enumerate(s):
                choices = self.m.answer(self.literal(u),k>0,k<len(row))
                v = row[k] if k<len(row) else ""
                dest = [a+z+v for a in dest for z in choices]
        for p in dest:
            yield Case(p,tuple(g))


MODES = ["300","301","310","311","2","1"]


def hints():
    # These orders are only a search heuristic. Every domain choice and
    # every completed order are verified in Lean.
    data = {
        '1': ["0642","","06432","","06452","","064352","","06742","","067423","","067452","","0674523",""],
        '2': ["0642","46210","06432","034612","","","","","42067","164207","472063","0742316","","","",""],
        '300': ["0642","06421","34206","342610","06542","065214","520634","0365241","60742","746210","346720","3467210","607524","7402165","6074352","34706521"],
        '301': ["0642","12460","06432","034621","06542","124605","520643","0346521","60742","612470","346072","3467201","607452","6512470","6075243","07346521"],
        '310': ["0642","06421","34602","034621","06542","065241","520643","0346521","60742","614270","607432","3461270","607425","7402165","6074352","34702165"],
        '311': ["0642","42160","20346","342610","06452","421605","034625","0346512","07642","647210","076423","6437021","076524","7421605","0765234","07342165"],
    }
    return {(m,k):list(map(int,s)) for m,arr in data.items()
            for k,s in enumerate(arr) if s}


def explore():
    orders = hints()
    src, binary = Model(SOURCE,3,14), Model(BINARY,10,13)
    raw, states, plans, queue = {}, {}, {}, []

    def register(s):
        if s not in states:
            states[s] = len(queue)
            queue.append(s)
        return states[s]

    def run(s,m,label=None):
        seq = []
        for mask in range(16):
            t = Trial(m,s,mask)
            if not t.possible:
                seq.append(None)
                continue
            selected = orders.get((label,mask))
            if selected is None:
                selected = t.schedule()
            seq.append(selected)
            for child in t.candidates(selected):
                if child not in raw:
                    target,sub = normalize(child) if label!='S' else (child,tuple(VARS))
                    raw[child] = register(target),sub
        plans[s] = seq

    register(initial('S'))
    for state in queue:
        run(state,src,'S')
    split = len(queue)
    for mode in MODES:
        run(initial(mode),binary,mode)
    direct = len(queue)
    for i,s in enumerate(queue):
        if i>=split:
            run(s,src)
    print(len(queue), "states,",split,"square states,",direct-split,"direct,",len(raw),"raw outcomes")
    print(len(src.payload),len(binary.payload),"source and binary gap keys")
    print(len(set(src.payload.values())),len(set(binary.payload.values())),"distinct replies")
    return src,binary,states,plans,raw,split,queue


if __name__ == '__main__':
    explore()
