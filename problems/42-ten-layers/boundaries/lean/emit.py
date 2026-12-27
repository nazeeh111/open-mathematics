"""Turn a binary prefix and square witness into a checkable Lean proof."""
from collections import deque
from itertools import product
import json
from pathlib import Path


def need(p, message):
    if not p:
        raise ValueError(message)


def load(base, stem):
    circuit = []
    for line in (base / (stem + ".txt")).read_text().splitlines():
        used, row = set(), []
        for pair in line.split():
            i, j = [int(x)-1 for x in pair.split(",")]
            need(0 <= i < j < 18 and not used.intersection([i, j]), "illegal comparator")
            used.update((i, j))
            row.append((i, j))
        circuit.append(row)
    obj = json.loads((base / (stem + ".json")).read_text())
    need(obj["n"] == 18 and 0 < len(obj["squares"]) <= 23, "wrong test count")
    return circuit, obj["squares"]


def follow(circuit, x):
    need(type(x) is int and 0 <= x < 2**18, "input out of range")
    a = [(x >> i) % 2 for i in range(18)]
    for row in circuit:
        for i, j in row:
            a[i], a[j] = min(a[i], a[j]), max(a[i], a[j])
    return sum(b << i for i, b in enumerate(a))


def path(links, start):
    routes, queue = {start: []}, deque([start])
    while queue:
        u = queue.popleft()
        if u == -start:
            return routes[u]
        for v, why in links[u].items():
            if v not in routes:
                routes[v] = routes[u] + [(u, v, why)]
                queue.append(v)


def literal(k):
    return "(.yes %d)" % k if k > 0 else "(.no %d)" % (-k)


def emit(base, stem):
    circuit, tests = load(base, stem)
    title = stem.capitalize()
    lines = ["import Certified", "", "open Boundary", "", "namespace " + title, "",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000", "",
             "def gates : Circuit := ["]
    lines += ["  " + ", ".join(f"({a},{b})" for a, b in row) +
              ("," if i+1 < len(circuit) else "]") for i, row in enumerate(circuit)]
    links = {i: {} for k in range(1, 18) for i in (k, -k)}
    for i in range(1, 17):
        links[i][-i-1] = f"Path.left {i}"
        links[i+1][-i] = f"Path.right {i}"
    probes, seen = [], {}
    for t, test in enumerate(tests):
        values = [follow(circuit, x) for x in test]
        lo, a, b, hi = values
        i, j = [pos for pos in range(18) if (a ^ b) & (1 << pos)]
        k = 18 - a.bit_count()
        for raw, value in zip(test, values):
            if raw in seen:
                continue
            seen[raw] = f"e{raw}"
            lines += ["", f"theorem e{raw} : Seen gates {value} {18-value.bit_count()} :=",
                      f"  seen {raw} (by decide) (by decide) (by decide)"]
        lines += ["", f"def t{t} : Probe gates :=",
                  f"  probe {k} {i} {j} {lo} {a} {b} {hi}",
                  "    (by decide) (by decide) (by decide)",
                  "    (by decide) (by decide) (by decide) (by decide)",
                  "    " + " ".join(seen[x] for x in test)]
        probes += [(f"t{t}", k, i, j), (f"(turn t{t} (by decide))", k, j, i)]
    for (a, k, i, j), (b, l, u, v) in product(probes, repeat=2):
        if i == u and j != v:
            links[-k][l] = f"Path.cross {a} {b} rfl (by decide)"
    choices = [(path(links, k), path(links, -k), k) for k in range(1, 18)]
    a, b, k = min(((a, b, k) for a, b, k in choices if a and b),
                  key=lambda x: len(x[0])+len(x[1]))
    for name, steps in (("forward", a), ("backward", b)):
        lines += ["", f"theorem {name} : Derivation gates " +
                  literal(steps[0][0]) + " " + literal(steps[-1][1]) + " := by"]
        for index, (u, v, why) in enumerate(steps):
            lines.append(f"  have r{index} : Derivation gates {literal(u)} {literal(v)} := {why}")
        derivation = "r0"
        for i in range(1, len(steps)):
            derivation = f"(Path.trans {derivation} r{i})"
        lines.append("  exact " + derivation)
    lines += ["", "theorem impossible (M N : Layer 18) : ¬ completes gates M N :=",
              f"  closed {k} forward backward M N", "", "end " + title,
              "", "#print axioms " + title + ".impossible"]
    return "\n".join(lines) + "\n"
