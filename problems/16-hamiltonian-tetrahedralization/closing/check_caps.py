"""Independent replays of the contact movement and polygon-cap lemmas."""
from itertools import combinations, product
from random import Random

from caps import Polygon, move_unit, turn
from check import cap_check, circuit, mates, order_check, partial, perfect
from strip import Plan, State, two_switches


def movement():
    total = 0
    for n in (4, 6):
        m = n+2
        match = [mates(p) for p in perfect(tuple(range(n)))]
        for x in combinations(range(m), n):
            for move in product([0, 1], repeat=n):
                y = tuple(a-b for a, b in zip(x, move))
                if len({t % m for t in y}) != n:
                    continue
                for p in match:
                    plan = Plan(m, State(x, p))
                    move_unit(plan, move)
                    assert plan.s.x == y
                    assert len(plan.trace) <= 3
                    partial(m, State(x, p), plan.s, plan.trace)
                    total += 1
    print(f"{total} legal movements")


def must_reject(test, *args):
    try:
        test(*args)
    except AssertionError:
        return
    raise AssertionError("corrupt certificate accepted")


def corruption_checks():
    m = 6
    fan = tuple((i, i+1, 5) for i in range(4))
    a = Polygon(fan)
    a.balance()
    x, y, left, right, trace = turn(m, a, a, 100, 0)
    circuit(m, x, y, trace, (left, right), (fan, fan))
    links, ports = right
    bad = dict(ports)
    assert bad[2] != bad[5]
    bad[2], bad[5] = bad[5], bad[2]
    must_reject(circuit, m, x, y, trace, (left, (links, bad)), (fan, fan))
    must_reject(cap_check, m, y, ([(0, 3)]+links[1:], ports), fan)
    p = (1, 0, 3, 2)
    q = (3, 2, 1, 0)
    wrong = q if y.p == p else p
    must_reject(cap_check, m, State(y.x, wrong), right, fan)

    first, out = two_switches(p, q, 3)
    order_check(p, q, 3, (first, out))
    must_reject(order_check, p, q, 3, (not first, out))
    must_reject(order_check, p, q, 3, (first, q))

    start = State((0, 1, 2, 3), p)
    plan = Plan(m, start)
    move_unit(plan, (1, 0, 0, 0))
    partial(m, start, plan.s, plan.trace)
    must_reject(partial, m, start, plan.s, plan.trace[:-1]+[()])
    wrong = q if plan.s.p == p else p
    must_reject(partial, m, start, State(plan.s.x, wrong), plan.trace)
    print("Seven corrupt certificates rejected")


def polygon(rng, m, mode):
    work = [(0, m-1)]
    faces = []
    while work:
        i, j = work.pop()
        if i+1 == j:
            continue
        if mode == "fan":
            t = i+1
        elif mode == "halves":
            t = (i+j)//2
        elif mode == "comb":
            t = rng.choice((i+1, j-1))
        else:
            t = rng.randrange(i+1, j)
        faces.append((i, t, j))
        work.extend([(i, t), (t, j)])
    p = Polygon(faces)
    p.balance()
    return p


def trials(count=90):
    rng = Random(71)
    family = ("fan", "halves", "comb", "mixed")
    cases = 0
    largest = 0
    for r in range(count):
        m = r+6 if r < count-1 else 257
        length = min(3*m, 92)+(r % 2)
        a, b = (polygon(rng, m, rng.choice(family)) for _ in range(2))
        node = rng.randrange(m-2)
        for e in a.adj[node]:
            x, y, cap1, cap2, trace = turn(m, a, b, length, e)
            assert len(trace) == length
            order = circuit(m, x, y, trace, (cap1, cap2),
                            (a.triangles, b.triangles))
            t = order.index(("c", 0, node))
            neighbor = a.edges[e][0] if a.edges[e][1] == node else a.edges[e][1]
            forbidden = (("c", 0, neighbor) if neighbor < m-2
                         else ("w", 0, neighbor-(m-2)))
            assert forbidden not in (order[t-1], order[(t+1) % len(order)])
            largest = max(largest, m)
            cases += 1
    print(f"{cases} complete polygon-cap cycles, largest circumference {largest}")


if __name__ == "__main__":
    assert __debug__, "run with assertions enabled"
    corruption_checks()
    movement()
    trials()
