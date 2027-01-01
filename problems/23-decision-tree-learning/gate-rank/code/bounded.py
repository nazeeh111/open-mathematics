"""Hidden monotone formulas of bounded local occurrence, at any depth.

Masks name original children. A board retains logical commitments. The
actual replay separately retains every raw answer, including replies
to questions that the minimax search has forgotten.
"""
from collections import Counter
from itertools import product
from typing import NamedTuple

import guards
import incidence
import learner
import paired
import sandwich as sn
import slot_search as ss
import stages
from trees import bits, demand


class Board(NamedTuple):
    rows: tuple
    groups: tuple   # AND groups of nonchains
    classes: tuple  # interchangeable remaining lists except original pure ANDs
    offset: tuple   # consumed runs on unfinished lists
    left: int       # unspent ordinary prices on nonchains
    earned: int     # ordinary cheap prices plus ordinary raw moves
    life: int       # remaining ordinary moves
    level: int = 0  # nonzero only within an automatic scan
    ones: int = 0   # confirmed pins during that scan, before repricing


class Step(NamedTuple):
    test: tuple
    branches: dict


def trim(parts, area):
    return tuple(group & area for group in parts if group & area)


def safe_ratio(degree, scale):
    pairs = degree*(4*degree**2+1)
    bound = degree*(2+pairs)+pairs
    dual = 4*degree**4*bound
    return 4*scale*(bound + degree**2*dual + 3 + pairs)


def width_limit(degree):
    return 32*(degree+1)**2


class Game:
    """One orientation, horizon and price scale. Store projected rows
    between ordinary moves. During scans retain entry names and prices.
    """
    def __init__(self, rows, slots, sign, horizon, room, cap, scale, *,
                 ratio=None, width=None, limit=None, stats=None):
        demand(room>=1 and cap>=1 and scale>=4 and horizon>=1, 'parameters')
        demand(sign in (0, 1), 'orientation')
        self.flip = 1-sign
        self.slots = slots
        self.rows = tuple(rows)
        self.degree = max([1]+[x.bit_count() for x in incidence.columns(self.rows).values()])
        self.flag = 4*(self.degree+1)
        self.limit = limit
        self.stats = Counter() if stats is None else stats
        self.work = 0
        self.ratio = safe_ratio(self.degree,scale) if ratio is None else ratio
        self.width = width_limit(self.degree) if width is None else width
        demand(self.ratio>0 and self.width>0,'scan parameters')
        self.room, self.cap, self.scale = room, cap, scale
        mask = sn.union(self.rows)
        self.H = sum(i for i in bits(mask) if not slots[i].chain)
        self.P = sum(i for i in bits(mask) if guards.pure(slots[i].chain,self.flip))
        self.C = mask & ~(self.H | self.P)
        self.simple = sn.union([v & self.P for v in self.rows
                                if (v & self.P).bit_count()<self.width])
        self.fee = {i:slots[i].fee for i in bits(self.H)}
        self.price = {i:min(cap,(f+scale-1)//scale) for i,f in self.fee.items()}
        self.cheap = sum(i for i,f in self.fee.items() if f<scale*cap)
        self.lines = {i:tuple((raw, None if b is None else b ^ self.flip)
                              for raw,b in slots[i].chain) for i in bits(self.C)}
        self.runs = {i:learner.split_runs(chain) for i,chain in self.lines.items()}
        self.start = Board(incidence.minimal(self.rows),tuple(bits(self.H)),
                           tuple(bits(self.C)),(),room,0,horizon)

    def tick(self):
        self.work += 1
        if self.limit is not None and self.work > self.limit:
            raise stages.Limit

    def amount(self, group):
        return stages.cost(group & self.H, self.price)

    def original(self, row):
        return 1+self.amount(row)+(row & self.C).bit_count()

    def advance(self, s, zero, one, *, progress=None, weight=0, credit=1):
        p = incidence.project(s.rows,zero,one)
        area = sn.union(p)
        history = s.offset if progress is None else progress
        new = s.earned+credit
        nxt = min(new,self.room).bit_length()
        q = 1 << (nxt-1) if nxt>min(s.earned,self.room).bit_length() else 0
        return Board(p,trim(s.groups,area),trim(s.classes,area),
                     tuple((i,r) for i,r in history if i & area),
                     s.left-weight,new,s.life-1,q)

    def release(self, s):
        p = incidence.project(s.rows,0,s.ones)
        area = sn.union(p)
        groups = stages.partition(p,s.groups,self.cheap)
        classes = stages.partition(p,tuple(bits(area & self.C)),self.C)
        self.stats['regroupings'] += 1
        return Board(p,groups,classes,tuple((i,r) for i,r in s.offset if i & area),
                     s.left,s.earned,s.life)

    def pending(self, s, bad, yes):
        return s._replace(rows=tuple(v for v in s.rows if not v & bad),
                          ones=s.ones|yes)

    def scan(self, s):
        """A reply is the first failed position or group. Zero denotes success."""
        row = stages.first(s.rows,0,s.ones,self.original,self.cap,
                           (self.room*self.ratio)**2,s.level**2)
        if row is None or not row:
            return row
        groups = tuple(g for g in s.groups if g & row and not g & s.ones)
        pure = tuple(bits(row & self.P & ~s.ones))
        others = tuple(bits(row & self.C & ~s.ones)) + groups
        fee = 2*self.scale*self.original(row)
        self.stats['attempts'] += 1

        def replies():
            for i in pure:
                yield i,fee,self.pending(s,i,0)
            yes = sum(pure)
            for i in others:
                demand(i & self.H & ~self.cheap == 0,'costly scan')
                yield i,fee,self.pending(s,i,yes)
                yes |= i
            yield 0,fee,self.pending(s,0,yes)
        return ('scan',pure,others,s.offset),replies()

    def raw_cost(self, mistake):
        # All game costs use units of half a fee.
        return 2*self.flag*int(mistake)-1

    def trigger(self, s, i, guess, incident):
        """The initial reply zero has key None. A one tests P portions.

        A tuple specifies one failed P slot per row, or zero for a
        confirmation or skip. No failed prefix becomes a positive pin.
        """
        yield None,self.raw_cost(guess==1),self.advance(s,i,0)
        options = [(0,*bits(v & self.P & ~i)) for v in incident]
        for word in product(*options):
            self.tick()
            bad = yes = 0
            for z,v in zip(word,incident):
                if v & bad:
                    if z:
                        break
                elif z:
                    if z & yes:
                        break
                    bad |= z
                else:
                    yes |= v & self.P
            else:
                demand(not bad & yes,'conflicting pins')
                # With no confirmation, all incident rows have failed.
                # The logical comparison may take zero even on a real one.
                flag = guess==0 or not yes
                yield word,self.raw_cost(flag),self.advance(s,bad,yes|i)

    def raw_moves(self, s):
        for i in bits(sn.union(s.rows) & self.P):
            for guess in ((1,0) if len(self.slots[i].chain)==1 else (1,)):
                if i & self.simple:
                    yield ('bit',i,guess), (
                        (0,self.raw_cost(guess!=0),self.advance(s,i,0)),
                        (1,self.raw_cost(guess!=1),self.advance(s,0,i)))
                else:
                    incident = tuple(v for v in s.rows if v&i)
                    self.stats['wide_moves'] += 1
                    yield ('batch',i,guess,incident), self.trigger(s,i,guess,incident)
        pos = dict(s.offset)
        for same in s.classes:
            choices = {}
            for i in bits(same):
                suffix = self.runs[i][pos.get(i,0):]
                stop = suffix[0][0][1]
                if stop not in choices or len(suffix)>choices[stop][0]:
                    choices[stop] = len(suffix),i
            for stop,(length,i) in choices.items():
                index = pos.get(i,0)
                run = self.runs[i][index]
                if stop is None:
                    for guess in (0,1):
                        yield ('literal',run[0][0],guess), (
                            (0,self.raw_cost(guess!=0),self.advance(s,i,0)),
                            (1,self.raw_cost(guess!=1),self.advance(s,0,i)))
                    continue
                hit = self.advance(s,0 if stop else i,i if stop else 0)
                if length==1:
                    after = self.advance(s,i if stop else 0,0 if stop else i)
                else:
                    progress = tuple(sorted((pos | {i:index+1}).items()))
                    after = self.advance(s,0,0,progress=progress)
                yield ('run',run), ((1,self.raw_cost(True),hit),(0,-1,after))

    def choices(self, s):
        for g in s.groups:
            price = self.amount(g)
            if price>s.left:
                continue
            fee = 2*stages.cost(g,self.fee)
            earn = price if g & self.cheap else 0
            yield ('group',g),(
                (0,fee,self.advance(s,g,0,weight=price,credit=earn)),
                (1,fee,self.advance(s,0,g,weight=price,credit=earn)))
        yield from self.raw_moves(s)

    def solve(self):
        """Minimize the maximum prefix bill. Cache between complete moves."""
        def play(*fields):
            self.tick()
            s = Board(*fields)
            if not s.rows or any(not v & ~s.ones for v in s.rows):
                return 0,int(bool(s.rows))
            if not s.life:
                return 0,None
            if s.level:
                scan = self.scan(s)
                if scan is None:
                    return (yield self.release(s))
                demand(scan!=0,'unrecognized terminal')
                choices = (scan,)
            else:
                choices = self.choices(s)
            best = None
            for test,responses in choices:
                self.tick()
                branches = {}
                worst = 0
                for key,cost,child in responses:
                    self.tick()
                    result = yield child
                    if result is None:
                        break
                    branches[key] = result[1]
                    worst = max(worst,cost+result[0])
                    if best is not None and worst>=best[0]:
                        break
                else:
                    demand(bool(branches),'no replies')
                    best = worst,Step(test,branches)
            return best
        try:
            result, used = ss.solve(self.start,play)
            self.stats['boards'] += used
            return result
        finally:
            self.stats['transitions'] += self.work
            self.stats['peak_work'] = max(self.stats['peak_work'],self.work)

    def reply(self, test, probe):
        """Use the actual answer cache in probe, even for unrecorded ones."""
        flip = self.flip

        def bit(i, guess):
            return probe(i, guess ^ flip) ^ flip

        def pure(i, guess=1):
            return int(all(bit(x,guess) for x,_ in self.slots[i].chain))

        def group(g):
            return int(all(probe(self.slots[i],0) ^ flip for i in bits(g)))

        kind = test[0]
        if kind=='group':
            return group(test[1])
        if kind=='bit':
            return pure(*test[1:])
        if kind=='literal':
            return bit(*test[1:])
        if kind=='run':
            return int(any(bit(x,1-stop)==stop for x,stop in test[1]))
        if kind=='batch':
            _,i,guess,incident = test
            if not pure(i,guess):
                return None
            out = []
            bad = yes = 0
            for v in incident:
                if v & bad:
                    out.append(0)
                    continue
                z = next((j for j in bits(v & self.P & ~(yes | i)) if not pure(j)),0)
                if z:
                    bad |= z
                else:
                    yes |= v & self.P
                out.append(z)
            return tuple(out)
        demand(kind=='scan','invalid action')
        _,unit,other,offset = test
        for j in unit:
            if not pure(j):
                return j
        pos = dict(offset)
        for j in other:
            if j & self.H:
                if not group(j):
                    return j
            else:
                # The unused suffix has a normal decision-list evaluation.
                value = None
                for run in self.runs[j][pos.get(j,0):]:
                    if run[0][1] is None:
                        value = bit(run[0][0],0)
                        break
                    stop = run[0][1]
                    if any(bit(x,1-stop)==stop for x,_ in run):
                        value = stop
                        break
                    value = 1-stop
                demand(value is not None,'empty chain')
                if not value:
                    return j
        return 0

    def direct(self, probe):
        """Exact extension at the move limit. The actual replay has
        reached its own distinct-probe cutoff before a new question.
        """
        def read(i):
            if i & self.H:
                return probe(self.slots[i],0) ^ self.flip
            for raw,stop in self.slots[i].chain:
                value = probe(raw,0 if stop is None else 1-stop)
                if stop is None or value == stop:
                    return value ^ self.flip
            raise ValueError('no last literal')

        return int(any(all(read(i) for i in bits(v)) for v in self.rows))

    def run(self, program, probe, log=None):
        while isinstance(program,Step):
            key = self.reply(program.test,probe)
            if log is not None:
                log.append((program.test[0],key))
            program = program.branches[key]
        if program is None:
            program = self.direct(probe)
        return program ^ self.flip


def replay(game, program, priority):
    """An optional subcube test uses the same cache as every later move."""
    def execute(probe):
        if priority is not None:
            i, lo, hi = priority
            pins = ((x,b) for b,mask in enumerate((lo,hi))
                    for j in bits(mask) for x,_ in game.slots[j].chain)
            if all(probe(x,b)==b for x,b in pins):
                return probe(game.slots[i],0)
        return game.run(program,probe)
    return execute


def orientations(pair, raw, parts, plans, sign, horizon, data):
    priority = [None]
    for i,child in plans.items():
        if not child.chain:
            pins = guards.matroid.pins(pair,raw,parts,i)
            if pins is not None:
                priority.append((i,*pins))
    largest = max([4]+[p.fee for p in plans.values() if not p.chain])
    for first in priority:
        rows = tuple(v for v in pair[sign] if first is None or not v & first[0])
        label = 'priority' if first else 'ordinary'
        # Include an exact direct plan even before the first rank level.
        init = Game(rows,plans,sign,horizon,1,1,4,stats=data)
        yield guards.explicit(replay(init,None,first),horizon,data), 'direct', sign
        seen = set()
        for room,cap,scale in stages.parameters(horizon,largest):
            if scale < 4:
                continue
            # A smaller ratio is an optional competing plan. Only the
            # automatically computed ratio is needed by the proof.
            for ratio in (None,1):
                task = Game(rows,plans,sign,horizon,room,cap,scale,
                            ratio=ratio,limit=8**horizon,stats=data)
                key = (room, cap, scale, task.ratio)
                if key in seen:
                    continue
                seen.add(key)
                data['trials'] += 1
                try:
                    result = task.solve()
                except stages.Limit:
                    data['timeouts'] += 1
                    continue
                if result is None:
                    continue
                data['feasible'] += 1
                program = replay(task,result[1],first)
                plan = guards.explicit(program,horizon,data)
                yield plan,label,sign


def one_gate(pair, raw, parts, plans, horizon, data, weights, budget, trace=None):
    """Certify a single set of child fees for all levels and orientations."""
    choices = []
    for sign in (1,0):
        choices.extend(orientations(pair,raw,parts,plans,sign,horizon,data))
    symmetric = guards.symmetric(pair,plans,horizon,data)
    if symmetric is not None:
        choices.append((symmetric,'classes',1))
    plan,method,sign = min(choices,key=lambda z:(z[0].fee,z[1]=='direct'))
    plan.fee = max(1,plan.fee)
    data[method] += 1
    data['dual'] += 1-sign
    if trace is not None:
        trace.append((horizon,sn.union(parts.values()),method,sign,
                      len(choices),plan.fee))
    return plan


def learn(n, size, epsilon, ask, stats=None, *, trace=None):
    """Return an ordinary tree. No decomposition or local bound is supplied."""
    demand(n>=0 and size>=1 and 0<epsilon<1,'invalid learner input')
    pair = guards.recover(n,size,ask,stats)
    return paired.compile_lists(pair,size,epsilon,stats,trace=trace,gate=one_gate)
