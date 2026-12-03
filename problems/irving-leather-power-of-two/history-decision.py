"""Generate or run an exact finite decision problem for a stable-matching threshold."""
import argparse
from itertools import permutations
import json
from math import factorial
from pathlib import Path
import re
import subprocess
import sys


def any_of(values):
    values = list(values)
    if not values:
        return 'false'
    if len(values) == 1:
        return values[0]
    return '(or ' + ' '.join(values) + ')'


def bv(number, width):
    return f'(_ bv{number} {width})'


def xor_path(n, ordered=False):
    if n & (n - 1):
        raise ValueError("the XOR control requires a power of two")
    swaps = []
    for t in range(n - 1):
        delta = t ^ (t + 1)
        for i in range(n):
            j = i ^ delta
            if i < j:
                event = (1 << i | 1 << j, i, j)
                swaps.append(event)
    if ordered:
        # Choose the least enabled event at each position of the support order.
        remaining, swaps = swaps, []
        while remaining:
            touched = 0
            enabled = []
            for pos, event in enumerate(remaining):
                if not touched & event[0]:
                    enabled.append((event[0], pos))
                touched |= event[0]
            _, first = min(enabled)
            swaps.append(remaining.pop(first))
    current = list(range(n))
    result = []
    for _, i, j in swaps:
        current[i], current[j] = current[j], current[i]
        result.append(tuple(current))
    return result


def generate(out, n, target, control, extremal=False, ordered=False, four_cut=False, split_costs=False, second_cut=False):
    steps = n * (n - 1) // 2
    rank_bits = max(1, (n - 1).bit_length())
    bits = target.bit_length()
    sort = f'(_ BitVec {bits})'
    one = bv(1, bits)
    limit = bv(target, bits)
    names = []

    def emit(line):
        out.write(line + '\n')

    def bind(name, typ, value):
        emit(f'(declare-const {name} {typ})')
        emit(f'(assert (= {name} {value}))')
        return name

    emit('(set-logic QF_BV)')
    emit('(set-option :produce-models true)')
    previous = [bv(i, rank_bits) for i in range(n)]
    history = [previous]
    counts = [one] * (1 << n)
    pinned = xor_path(n, ordered) if control else []
    for t in range(steps):
        row = [f'p_{t}_{i}' for i in range(n)]
        names.extend(row)
        change = []
        for i, value in enumerate(row):
            emit(f'(declare-const {value} (_ BitVec {rank_bits}))')
            if n < 1 << rank_bits:
                emit(f'(assert (bvult {value} {bv(n, rank_bits)}))')
            changed = bind(f'change_{t}_{i}', 'Bool', f'(distinct {value} {previous[i]})')
            change.append(changed)
            for old in history[:-1]:
                emit(f'(assert (=> {changed} (distinct {value} {old[i]})))')
            if control:
                emit(f'(assert (= {value} {bv(pinned[t][i], rank_bits)}))')
        emit('(assert (distinct ' + ' '.join(row) + '))')
        active = bind(f'active_{t}', 'Bool', any_of(change))
        if ordered:
            mask_expr = bv(0,n)
            for i in range(n):
                mask_expr = f'(bvor {mask_expr} (ite {change[i]} {bv(1<<i,n)} {bv(0,n)}))'
            mask = bind(f'moved_{t}', f'(_ BitVec {n})', mask_expr)
            blocked = 'false'
            for j in reversed(range(t)):
                earlier = f'moved_{j}'
                clash = f'(distinct (bvand {mask} {earlier}) {bv(0,n)})'
                blocked = bind(f'clash_{t}_{j}', 'Bool', f'(or {blocked} {clash})')
                emit(f'(assert (or (not {active}) {blocked} (bvule {earlier} {mask})))')
        if t:
            emit(f'(assert (=> {active} active_{t-1}))')
        elif not four_cut:
            # Every nontrivial maximal chain can start with one cycle in this form.
            starts = [f'(not {active})']
            for size in range(2, n + 1):
                first = [(i + 1) % size if i < size else i for i in range(n)]
                starts.append('(and ' + ' '.join(f'(= {v} {bv(x,rank_bits)})'
                                                  for v, x in zip(row, first)) + ')')
            emit('(assert ' + any_of(starts) + ')')

        # Lookup counts[S minus moved men] for every fixed S using n mask passes.
        restricted = counts[:]
        for i in range(n):
            bit = 1 << i
            for s in range(1 << n):
                if s & bit and restricted[s] != restricted[s ^ bit]:
                    expr = f'(ite {change[i]} {restricted[s ^ bit]} {restricted[s]})'
                    restricted[s] = bind(f'restrict_{t}_{i}_{s}', sort, expr)
        updated = [one] * (1 << n)
        for s in range(1 << n):
            if s.bit_count() < 2:
                continue
            outside = any_of(change[i] for i in range(n) if not (s >> i & 1))
            allow = f'(and {active} (not {outside}))'
            a, b = restricted[s], counts[s]
            # Both operands are capped; the subtraction cannot underflow.
            capped = f'(ite (bvule {a} (bvsub {limit} {b})) (bvadd {a} {b}) {limit})'
            updated[s] = bind(f'count_{t}_{s}', sort, f'(ite {allow} {capped} {a})')
        counts = updated
        previous = row
        history.append(row)
    if four_cut:
        # Width four supplies a convex block of four swaps. Reversing a
        # normalized history lets the shorter segment come first.
        allowed_costs = {}
        prefix_cost = [bv(0, 8)]
        if split_costs:
            replay = Path(__file__).with_name('split-obstructions.txt').read_text()
            label = 'Possible costs of the smaller and larger sides of a most-balanced cut:'
            for line in replay.split(label + '\n', 1)[1].splitlines():
                fields = line.split()
                stable_pairs = int(fields[0])
                for entry in fields[1:]:
                    low, high, cap = map(int, re.fullmatch(r'(\d+)\+(\d+)\((\d+)\)', entry).groups())
                    assert low <= high and low + high == stable_pairs - 16
                    if cap >= target:
                        allowed_costs.setdefault(stable_pairs - 8, []).append(low)
            for t in range(steps):
                value = prefix_cost[-1]
                for i in range(n):
                    value = f'(bvadd {value} (ite change_{t}_{i} {bv(1,8)} {bv(0,8)}))'
                prefix_cost.append(bind(f'prefix_cost_{t+1}', '(_ BitVec 8)', value))
        if second_cut:
            # 0,1,2 denote the head, marked antichain, and tail respectively.
            last = [bv(0,2)] * n
            marked = [[] for _ in range(n)]
            for t in range(steps):
                phase = f'phase_{t}'
                emit(f'(declare-const {phase} (_ BitVec 2))')
                emit(f'(assert (bvule {phase} {bv(2,2)}))')
                mark = bind(f'mark_{t}', 'Bool', f'(= {phase} {bv(1,2)})')
                changed = bv(0,4)
                for i in range(n):
                    move = f'change_{t}_{i}'
                    changed = f'(bvadd {changed} (ite {move} {bv(1,4)} {bv(0,4)}))'
                    emit(f'(assert (=> {move} (bvule {last[i]} {phase})))')
                    marked[i].append(bind(f'hit_{t}_{i}', 'Bool', f'(and {mark} {move})'))
                    last[i] = bind(f'last_{t}_{i}', '(_ BitVec 2)', f'(ite {move} {phase} {last[i]})')
                emit(f'(assert (=> {mark} (= {changed} {bv(2,4)})))')
            for hits in marked:
                emit('(assert ' + any_of(hits) + ')')
                for j, hit in enumerate(hits):
                    if j:
                        emit(f'(assert (=> {hit} (not {any_of(hits[:j])})))')
        slots = []
        for start in range((steps-4)//2+1):
            checks = []
            for pair in range(4):
                t = start+pair
                for i in range(8):
                    previous_owner = i^1 if i//2==pair else i
                    checks.append(f'(= {history[t+1][i]} {history[t][previous_owner]})')
            if second_cut:
                checks.append(any_of(f'mark_{t}' for t in range(steps) if not start <= t < start+4))
            if split_costs:
                choices = []
                for total, smaller in allowed_costs.items():
                    lows = any_of(f'(= {prefix_cost[start]} {bv(low,8)})' for low in smaller)
                    choices.append(f'(and (= {prefix_cost[-1]} {bv(total,8)}) {lows})')
                checks.append(any_of(choices))
            slots.append('(and ' + ' '.join(checks) + ')')
        emit('(assert ' + any_of(slots) + ')')
        if target > 268:
            # The first-rotation certificate gives at most 268 for at most 59 stable pairs.
            changes = [f'(ite change_{t}_{i} {bv(1,8)} {bv(0,8)})'
                       for t in range(steps) for i in range(n)]
            while len(changes)>1:
                changes = [f'(bvadd {changes[j]} {changes[j+1]})' if j+1<len(changes)
                           else changes[j] for j in range(0,len(changes),2)]
            emit(f'(assert (bvuge {changes[0]} {bv(52,8)}))')
    if extremal:
        # It suffices to represent a normalized profile attaining the global maximum.
        # A used chord can refer to any row in the entire history, in either direction.
        for i in range(n):
            for w in range(n):
                used = any_of(f'(= {r[i]} {bv(w,rank_bits)})' for r in history)
                bind(f'used_{i}_{w}', 'Bool', used)
        for side in ('initial','final'):
            positions = [f'{side}_topo_{i}' for i in range(n)]
            for pos in positions:
                emit(f'(declare-const {pos} (_ BitVec {rank_bits}))')
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    occupied = f'used_{i}_{j}' if side=='initial' else any_of(
                        f'(and (= {previous[j]} {bv(w,rank_bits)}) used_{i}_{w})'
                        for w in range(n))
                    emit(f'(assert (or {occupied} (bvult {positions[i]} {positions[j]})))')
        for t in range(steps):
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    old_partner_used = any_of(
                        f'(and (= {history[t][j]} {bv(w,rank_bits)}) used_{i}_{w})'
                        for w in range(n))
                    emit(f'(assert (=> (and change_{t}_{i} change_{t}_{j}) {old_partner_used}))')
    emit(f'(assert (= {counts[-1]} {limit}))')
    return names


def certify(n, rows, target):
    path = [tuple(range(n)), *rows]
    men, women = [], []
    for i in range(n):
        visited = list(dict.fromkeys(p[i] for p in path))
        men.append(visited + sorted(set(range(n)) - set(visited)))
    for w in range(n):
        visited = list(dict.fromkeys(p.index(w) for p in path))[::-1]
        women.append(visited + sorted(set(range(n)) - set(visited)))
    matches = []
    for p in permutations(range(n)):
        if all(women[w].index(p.index(w)) < women[w].index(i)
               for i in range(n) for w in men[i][:men[i].index(p[i])]):
            matches.append(p)
    if len(matches) < target or len(set(matches)) != len(matches):
        raise ValueError("independent blocking-pair certificate failed")
    return dict(men=men, women=women, stable_matchings=matches)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('size', type=int)
    parser.add_argument('threshold', type=int)
    parser.add_argument('--z3', help='run this Z3 executable; otherwise print SMT-LIB')
    parser.add_argument('--seconds', type=int, default=120)
    parser.add_argument('--xor-control', action='store_true')
    parser.add_argument('--second-cut', action='store_true', help='require a second full antichain of swaps at order eight')
    parser.add_argument('--split-costs', action='store_true', help='enforce the verified most-balanced cut cost table for an excess')
    parser.add_argument('--four-cut', action='store_true', help='use the proved width-four necessity at order eight above 268')
    parser.add_argument('--ordered-events', action='store_true', help='choose the least commuting order of move supports')
    parser.add_argument('--extremal', action='store_true', help='add endpoint and rotation support necessary conditions for a maximizer')
    parser.add_argument('--certificate', type=Path)
    args = parser.parse_args()
    n, target = args.size, args.threshold
    if n < 1 or target < 1 or args.seconds < 1:
        parser.error('size, threshold and seconds must be positive')
    if args.second_cut:
        args.four_cut = True
    if args.split_costs:
        args.four_cut = True
        if target <= 268 and not args.xor_control:
            parser.error('the split-cost table applies above 268, or as a diagnostic with the pinned XOR control')
    if args.four_cut and (n!=8 or (target<=268 and not args.xor_control) or args.ordered_events):
        parser.error('the four-cut reduction applies at order eight above 268 or to the pinned XOR control; whole-path ordering is incompatible')
    if not args.z3:
        generate(sys.stdout, n, target, args.xor_control, args.extremal, args.ordered_events, args.four_cut, args.split_costs, args.second_cut)
        print('(check-sat)')
        return
    proc = subprocess.Popen([args.z3, '-in', '-smt2'], stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, text=True)
    with proc.stdin as out:
        out.write(f'(set-option :timeout {1000*args.seconds})\n')
        names = generate(out, n, target, args.xor_control, args.extremal, args.ordered_events, args.four_cut, args.split_costs, args.second_cut)
        out.write('(check-sat)\n')
        out.flush()
        result = proc.stdout.readline().strip()
        print(result, flush=True)
        if result == 'sat':
            rows = []
            if names:
                out.write('(get-value (' + ' '.join(names) + '))\n')
                out.write('(exit)\n')
                out.flush()
                raw = proc.stdout.read()
                def integer(v):
                    return int(v[2:], 2 if v.startswith('#b') else 16)
                pairs = re.findall(r'\((p_\d+_\d+)\s+(#[bx][a-fA-F0-9]+)\)', raw)
                assignment = {v: integer(x) for v, x in pairs}
                values = [assignment[v] for v in names]
                rows = [tuple(values[i:i+n]) for i in range(0,len(values),n)]
            witness = certify(n, rows, target)
            print('directly verified stable matchings:', len(witness['stable_matchings']),
                  'among', factorial(n), 'bijections')
            if args.certificate:
                args.certificate.write_text(json.dumps(witness) + '\n')
        elif result == 'unknown':
            out.write('(get-info :reason-unknown)\n')
            out.flush()
            print(proc.stdout.readline().strip())
        elif result != 'unsat':
            raise RuntimeError(result or 'solver closed before reporting status')
    if proc.wait() != 0:
        raise RuntimeError("solver returned an error")


if __name__ == '__main__':
    main()
