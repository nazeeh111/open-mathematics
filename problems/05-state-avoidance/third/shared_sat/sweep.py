import argparse
from collections import deque
from pathlib import Path

from synthesize import build_problem, solve


def original_dfa(row, x, y):
    period = len(row)
    anchors = (0, 1, x + 1, y + 1)
    clock = [0] + [1 + (t + 1) % period for t in range(period)]
    gate = [1] + [anchors[value] for value in row]
    return clock, gate


def exact_distances(letters):
    n = len(letters[0])
    full = frozenset(range(n))
    for root in range(n):
        reached = {root}
        pending = [root]
        while pending:
            state = pending.pop()
            for letter in letters:
                neighbor = letter[state]
                if neighbor not in reached:
                    reached.add(neighbor)
                    pending.append(neighbor)
        assert len(reached) == n
    queue = deque([(full, 0)])
    seen = {full}
    avoid, reset = None, None
    while queue:
        current, distance = queue.popleft()
        if avoid is None and 0 not in current:
            avoid = distance
        if reset is None and len(current) == 1:
            reset = distance
        if avoid is not None and reset is not None:
            break
        for letter in letters:
            image = frozenset(letter[state] for state in current)
            if image not in seen:
                seen.add(image)
                queue.append((image, distance + 1))
    return avoid, reset


def check(period, bound, z3, timeout):
    problem, query = build_problem(period, bound)
    status, model = solve(problem, query, z3, timeout)
    if status != "sat":
        return status, None
    row, (x, y) = model[:period], model[period:]
    avoid, reset = exact_distances(original_dfa(row, x, y))
    assert avoid is not None and avoid >= bound and reset is not None
    return status, (avoid, reset, x, y, "".join(map(str, row)))


def maximize(period, z3, timeout):
    possible = 1
    impossible = 4 * period + 2
    best = None
    while impossible - possible > 1:
        probe = (possible + impossible) // 2
        status, data = check(period, probe, z3, timeout)
        if status == "sat":
            best = data
            possible = data[0]
        elif status == "unsat":
            impossible = probe
        else:
            print(f"{period} threshold={probe} {status} interval={possible}..{impossible-1}", flush=True)
            return
    if best is None:
        print(f"{period} no synchronizing rank-four table", flush=True)
    else:
        avoid, reset, x, y, row = best
        print(f"{period} max={avoid} empty-at={impossible} reset={reset} x={x} y={y} row={row}", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("periods", type=int, nargs="+")
    parser.add_argument("--z3", default="z3")
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--threshold", type=int)
    parser.add_argument("--equality", action="store_true")
    parser.add_argument("--maximize", action="store_true")
    args = parser.parse_args()
    for period in args.periods:
        if args.maximize:
            maximize(period, args.z3, args.timeout)
        else:
            threshold = args.threshold or 2 * period + (not args.equality)
            status, data = check(period, threshold, args.z3, args.timeout)
            suffix = ""
            if data:
                avoid, reset, x, y, row = data
                suffix = f" distance={avoid} reset={reset} x={x} y={y} row={row}"
            print(f"{period} threshold={threshold} {status}{suffix}", flush=True)


if __name__ == "__main__":
    main()
