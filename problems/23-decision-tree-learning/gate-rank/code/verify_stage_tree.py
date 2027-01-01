"""One hidden 15-bit instance and one direct test of the staged option."""
from collections import Counter
from fractions import Fraction

import paired
import stages
import slot_search as ss
from trees import demand
from verify_guards import audit
from verify_pair_votes import emit


def majority(x):
    return int(x.bit_count() >= 2)


def target(x):
    a,b,c,d,e = [majority((x>>(3*i))&7) for i in range(5)]
    return int((a and b) or (b and c) or (c and d) or (d and e))


def example():
    # C=0 leaves AB or DE, C=1 leaves B or D, so a tree with
    # at most five majority calls per path suffices.
    for eps in (Fraction(1,65536),Fraction(1,16)):
        data = {}
        trace = []
        visited = set()
        def ask(x):
            demand(x not in visited and 0<=x<32768, 'query')
            visited.add(x)
            return target(x)
        tree = stages.learn(15, 6**5, eps, ask, data, trace=trace)
        wrong = audit(tree,15,target,data,eps)
        demand(len(visited)==data['queries'] and data.get('stage_games',0)>0 and
               trace[-1][2].startswith('staged'),
               'missing staged trials')
        emit(queries=len(visited), epsilon=str(eps), leaves=data['leaves'],
             depth=data['depth'], errors=wrong, stages=data.get('stage_trials',0),
             stage_states=data.get('stage_states',0), tried=data.get('stage_games',0),
             trace=trace[-1], words=32768)


def options():
    # Isolate selection inside an offered strategy without relying
    # on it beating other options at the root of a small example.
    names = (1,2,4,8,16)
    rows = (3,6,12,24)
    fees = (6,7,8,6,7)
    plans = {i:ss.Plan(None,fee) for i,fee in zip(names,fees)}
    positions = {v:k for k,v in plans.items()}
    stats = Counter()
    def finish(live, slots, read, horizon, data):
        game = stages.plan_game(live,slots,horizon,data)
        return stages.play_or_scan(live,read,game)
    task = paired.strategy(rows,plans,1,8,stats,finisher=finish)
    for word in range(32):
        probes = []
        def ask(source,prediction):
            i = positions[source]
            demand(i not in probes,'repeated logical test')
            probes.append(i)
            return int(bool(word&i))
        ok = task(ask)
        demand(ok==any((p&word)==p for p in rows),'wrong end result')
    demand(stats['stage_games']==32, 'game not reached')
    emit(words=32, **stats)


if __name__ == '__main__':
    options()
    example()
