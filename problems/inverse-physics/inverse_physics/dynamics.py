"""Finite active diagnosis with hidden state and irreversible actions.

Each transition is (world, state, experiment, observed symbol, next_state).
All symbols and state identifiers are strings. A transition list can encode
nondeterministic disturbances. A world is retained whenever one path survives.
"""

from fractions import Fraction as F
from math import inf

from .core import Plan, _label, number


def _maximal(family):
    out = []
    for s in sorted(set(family), key=lambda z: (-len(z), sorted(z))):
        if s and not any(s <= larger for larger in out):
            out.append(s)
    return frozenset(out)


class Dynamics:
    """Actions must be valid in every still-possible state before being used."""

    def __init__(self, initial, reports, costs, transitions):
        if not initial or set(reports) != set(initial):
            raise ValueError("need one initial state and report rule per world")
        self.initial = frozenset((_label(w), _label(s)) for w, s in initial.items())
        self.reports = {
            w: frozenset(_label(t) for t in ([r] if isinstance(r, str) else r))
            for w, r in reports.items()
        }
        if not all(self.reports.values()):
            raise ValueError("a world has no acceptable report")
        self.costs = {_label(a): number(c) for a, c in costs.items()}
        if any(c <= 0 for c in self.costs.values()):
            raise ValueError("costs must be positive")
        self.edges = {}
        for w, s, a, y, t in transitions:
            if w not in reports or a not in costs:
                raise ValueError("unknown world or experiment")
            self.edges.setdefault((w, _label(s), a), set()).add((_label(y), _label(t)))

    def accepted(self, state):
        if not state:
            raise ValueError("empty belief")
        return sorted(frozenset.intersection(*(self.reports[w] for w, s in state)))

    def predict(self, state, experiment):
        if not state or experiment not in self.costs:
            raise ValueError("unknown state or action")
        branches = {}
        for w, s in state:
            edges = self.edges.get((w, s, experiment))
            if not edges:
                raise ValueError("action unavailable in a surviving world")
            for y, t in edges:
                branches.setdefault(y, set()).add((w, t))
        return {y: frozenset(poss) for y, poss in sorted(branches.items())}

    def observe(self, state, experiment, symbol):
        after = self.predict(state, experiment)
        if symbol not in after:
            raise ValueError("inconsistent evidence: no trajectory gives this symbol")
        return after[symbol]

    def _graph(self, start, fixed):
        """Enumerate exactly the reachable finite game, retaining self-loops."""
        graph = {}
        todo = [start]
        while todo:
            key = todo.pop()
            if key in graph:
                continue
            graph[key] = {}
            group = key if fixed else [key]
            if all(self.accepted(s) for s in group):
                continue
            for a in sorted(self.costs):
                if any(not self.edges.get((w, s, a)) for g in group for w, s in g):
                    continue
                children = _maximal(t for g in group for t in self.predict(g, a).values())
                # Open-loop control must cover the whole family using the same suffix.
                targets = (children,) if fixed else tuple(children)
                graph[key][a] = targets
                todo.extend(t for t in targets if t not in graph)
        return graph

    def plan(self, state=None, *, fixed=False):
        """Exact worst cost, or infinity. Fixed plans list the entire word."""
        state = self.initial if state is None else frozenset(state)
        ok = self.accepted(state)
        if ok:
            return Plan(F(0), report=ok[0])
        start = frozenset([state]) if fixed else state
        graph = self._graph(start, fixed)
        value = {
            s: (Plan(F(0)) if all(self.accepted(t) for t in (s if fixed else [s])) else Plan(inf))
            for s in graph
        }
        for _ in range(len(graph)):
            updated = dict(value)
            for s, actions in graph.items():
                for action, children in actions.items():
                    cost = self.costs[action] + max(value[h].cost for h in children)
                    if cost < updated[s].cost:
                        suffix = value[children[0]].tests if fixed else ()
                        updated[s] = Plan(cost, (action,) + suffix)
            if value == updated:
                break
            value = updated
        return value[start]


def tracer(depth=3):
    """One packet traverses a binary routing tree at one edge per tick.

    Instrument a single junction per tick. The dot indicates a missed packet.
    After the final split there are no more informative actions.
    """
    if type(depth) is not int or depth < 1:
        raise ValueError("positive integral depth required")
    worlds = [format(i, f"0{depth}b") for i in range(2**depth)]
    menu, edges = {}, []
    for t in range(depth):
        for j in range(2**t):
            prefix = format(j, f"0{t}b") if t else ""
            a = "root" if not prefix else "at-" + prefix
            menu[a] = 1
            for w in worlds:
                y = w[t] if w.startswith(prefix) else "."
                edges.append((w, str(t), a, y, str(t + 1)))
    return Dynamics(dict.fromkeys(worlds, "0"), {w: w for w in worlds}, menu, edges)
