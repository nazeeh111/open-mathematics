"""Regenerate the pure-Lean terminal/transit exclusion proofs with CaDiCaL."""
import argparse
from itertools import combinations
from pathlib import Path
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
seed = run_path(str(HERE / "traceable-boundary-example.py"))
DEFAULT_OUTPUT = HERE.parent / "lean/SeedTerminalProfiles.lean"


def degree_solutions(edges, n, s, t):
    incident = [{j for j, pair in enumerate(edges) if v in pair} for v in range(n)]
    targets = [2 - int(v in (s,t)) for v in range(n)]

    def search(used, excluded):
        while True:
            previous = len(used) + len(excluded)
            branch = None
            for at, goal in zip(incident, targets):
                remaining = at - used - excluded
                need = goal - len(at & used)
                if not 0 <= need <= len(remaining):
                    return
                if need == 0:
                    excluded.update(remaining)
                elif need == len(remaining):
                    used.update(remaining)
                elif branch is None or len(remaining) < len(branch):
                    branch = remaining
            if previous == len(used) + len(excluded):
                break
        if branch is None:
            yield frozenset(used)
            return
        e = min(branch)
        yield from search(used | {e}, excluded.copy())
        yield from search(used.copy(), excluded | {e})

    yield from search(set(),set())


def disconnected_cuts(edges, n, s, t):
    remaining = set()
    cuts = {}
    for used in degree_solutions(edges,n,s,t):
        remaining.add(used)
        adjacent = [set() for _ in range(n)]
        for j in used:
            u,v = edges[j]
            adjacent[u].add(v)
            adjacent[v].add(u)
        unseen = set(range(n))
        while unseen:
            first = min(unseen)
            unseen.remove(first)
            reached = [first]
            for u in reached:
                for v in sorted(adjacent[u] & unseen):
                    reached.append(v)
                    unseen.remove(v)
            side = set(reached)
            assert len(side) < n
            if len(side) * 2 > n:
                side = set(range(n)) - side
            cuts.setdefault(frozenset(side),set()).add(used)
    chosen = []
    while remaining:
        side = max(cuts, key=lambda c: (len(cuts[c] & remaining), -sum(1 << i for i in c)))
        remaining -= cuts[side]
        chosen.append(side)
    return chosen


def list_literal(values):
    return "[" + ", ".join(map(str,values)) + "]"


def pairs_literal(pairs):
    return list_literal(f"({a}, {b})" for a,b in pairs)


def trace(cadical, edges, n, s, t, sides):
    cnf = []
    for v in range(n):
        inc = [j+1 for j,e in enumerate(edges) if v in e]
        goal = 1 if v in (s,t) else 2
        cnf.extend(combinations(inc, len(inc)-goal+1))
        cnf.extend([-e for e in c] for c in combinations(inc, goal+1))
    cnf.extend([j+1 for j,(v,w) in enumerate(edges) if (v in side) != (w in side)]
               for side in sides)
    with TemporaryDirectory() as temporary:
        inp, out = [Path(temporary) / f for f in ("graph.cnf","proof.lrat")]
        inp.write_text(f"p cnf {len(edges)} {len(cnf)}\n" + "".join(
            " ".join(map(str,c)) + " 0\n" for c in cnf))
        result = subprocess.run([cadical,"--plain","--lrat","--no-binary","-q",inp,out],
                                capture_output=True)
        assert result.returncode == 20, result.stderr
        steps = []
        for line in out.read_text().splitlines():
            tokens = line.split()
            if tokens[1] == "d":  # Retaining already-proved clauses is sound.
                continue
            assert int(tokens[0]) == len(cnf) + len(steps) + 1
            pivot = tokens.index("0")
            literals = list(map(int,tokens[1:pivot]))
            hints = list(map(int,tokens[pivot+1:-1]))
            assert all(i > 0 for i in hints)  # Only RUP steps are used.
            clause = [(abs(i)-1, "true" if i > 0 else "false") for i in literals]
            steps.append(f"({pairs_literal(clause)}, {list_literal(i-1 for i in hints)})")
            if not literals:
                return steps
    raise ValueError("missing empty clause")


def emit(name, sphere, cap, cadical):
    keys, ports, path = seed["profile"](sphere, cap)
    edges = [(i,j) for i,v in enumerate(keys) for j,w in enumerate(keys)
             if i < j and len(sphere[v] & sphere[w]) == 2]
    if name == "terminal":
        pairs = [(21,t) for t in keys if t != 21 and not path(21,t)] + [(14,18)]
        assert ports == [14,18,21] and len(pairs) == 17
    else:
        pairs = [(s,t) for s,t in combinations(ports,2) if not path(s,t)]
        assert pairs == [(15,22),(21,22)]
    lines = [f"def {name} : Graph := ⟨{len(keys)}, {pairs_literal(edges)}⟩",
             f"def {name}Labels : List Nat := {list_literal(keys)}"]
    site = 0 if name == "terminal" else 2
    lines += [f"theorem {name}_from_seed : {name} = siteGraph {site} := by decide",""]
    for s,t in pairs:
        here, there = keys.index(s), keys.index(t)
        sides = disconnected_cuts(edges,len(keys),here,there)
        proof = trace(cadical,edges,len(keys),here,there,sides)
        title = f"{name}_{s}_{t}"
        literals = list_literal(hex(sum(1 << i for i in side)) for side in sides)
        lines += [f"-- Source labels {s} and {t}.",
                  f"private def {title}_proof : List Step := [\n  " + ",\n  ".join(proof) + "]",
                  f"theorem {title} (x : Nat → Bool) : ¬ SpanningPath {name} {here} {there} x := by",
                  f"  apply reject _ _ _ {literals} (by decide) _ x",
                  f"  apply replay_sound _ {title}_proof", "  decide", ""]
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cadical",default="cadical")
    parser.add_argument("--output",type=Path,default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    lines = ["import SeedTerminal", "namespace SeedTerminal", "set_option maxRecDepth 10000",
             "set_option maxHeartbeats 0", ""]
    lines += emit("terminal",seed["terminal"](),17,args.cadical)
    lines += emit("transit",dict(enumerate(map(frozenset, seed["TRANSIT"]))),18,args.cadical)
    lines += ["end SeedTerminal",""]
    args.output.write_text("\n".join(lines))


if __name__ == "__main__":
    main()
