"""Check CaDiCaL prefix exclusions by unit propagation and extract their rows.

solve_core(system, case, solver, seconds) returns (status, row_indices).
Rows index system.rows and system.offsets. For an UNSAT result every
derived clause used by the final contradiction has its unit propagation
hints checked here. Each original input clause in that proof contributes
its coefficient-row index. Extra unused proof lines and deletions do not
affect logical implication. A non-RUP proof is not certified.

conditions(system, row_indices) returns affine forms and required signs,
including equality requirements for positive site aliases used by the
core. Together these suffice to transport the core to new geometries.
"""
from argparse import ArgumentParser
from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
import subprocess

from tap_chambers import normal_form
from tap_prefix_sat import CASES, EXAMPLE, OFFSETS, build, cadical, cnf, transform


def _rup(clause, hints, lookup):
    """Return antecedents actually used to force a conflict under ¬clause."""
    assigned = {}
    for lit in clause:
        if abs(lit) in assigned and assigned[abs(lit)] != (lit < 0):
            return ()  # tautology
        assigned[abs(lit)] = lit < 0
    used = []
    for h in hints:
        if h <= 0:
            raise ValueError("selected proof needs a RAT step")
        undecided = None
        for lit in lookup(h):
            val = assigned.get(abs(lit))
            if val is None:
                if undecided is not None and lit != undecided:
                    break
                undecided = lit
            elif val == (lit > 0):
                break
        else:
            used.append(h)
            if undecided is None:
                return tuple(used)
            assigned[abs(undecided)] = undecided > 0
    raise ValueError("selected hints did not unit-propagate to a conflict")


def check(clauses, clause_rows, path):
    n = len(clauses)
    assert len(clause_rows) == n
    # A contradictory input clause is already a certificate.
    for i,c in enumerate(clauses):
        if not c:
            return (clause_rows[i],)
    lemmas = {}
    goal = None
    with path.open() as stream:
        for line in stream:
            f = line.split()
            if not f or f[0] == 'c' or f[1] == 'd':
                continue
            idx = int(f[0])
            if idx <= n or idx in lemmas or f[-1] != '0':
                raise ValueError("invalid proof clause identifier or terminator")
            end = f.index('0',1)
            clause = tuple(map(int,f[1:end]))
            hints = tuple(map(int,f[end+1:-1]))
            if any(abs(h) >= idx or not h for h in hints):
                raise ValueError("proof references a non-earlier identifier")
            lemmas[idx] = (clause, hints)
            if not clause:
                goal = idx
                break
    if goal is None:
        raise ValueError("proof has no derived empty clause")

    def lookup(i):
        return clauses[i-1] if i <= n else lemmas[i][0]

    rows, seen, pending = set(), set(), [goal]
    while pending:
        i = pending.pop()
        if i in seen:
            continue
        seen.add(i)
        if i <= n:
            rows.add(clause_rows[i-1])
        else:
            clause,hints = lemmas[i]
            pending.extend(_rup(clause,hints,lookup))
    return tuple(sorted(rows))


def solve_core(system, case, solver, seconds=0, encoding="split"):
    owners = []
    nv, cs = cnf(system,case,encoding,owners)
    # The anonymous artifacts live inside the project working-state folder.
    scratch = Path(__file__).resolve().parent/".fold-run"/"sparse"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch) as td:
        formula, proof = Path(td)/"input.cnf", Path(td)/"proof.lrat"
        with formula.open("w") as f:
            f.write(f"p cnf {nv} {len(cs)}\n")
            f.writelines(" ".join(map(str,c))+" 0\n" for c in cs)
        for config in ([],["--plain"]):
            args=[str(solver),"-q","--lrat","--no-binary",*config]
            if seconds:
                args.extend(["-t",str(seconds)])
            ret=subprocess.run([*args,str(formula),str(proof)],capture_output=True,text=True)
            if ret.returncode==10 and "s SATISFIABLE" in ret.stdout:
                from tap_prefix_sat import check_model
                check_model(system,case,cs,ret.stdout)
                return "SAT",()
            if ret.returncode==0 and any(line.strip() in {"c UNKNOWN","s UNKNOWN"} for line in ret.stdout.splitlines()):
                return "UNKNOWN",()
            if ret.returncode!=20 or "s UNSATISFIABLE" not in ret.stdout:
                raise RuntimeError(f"solver returned {ret.returncode}: {ret.stderr[-300:]}")
            try:
                return "UNSAT",check(cs,owners,proof)
            except ValueError:
                if config:
                    raise
    raise AssertionError("unreachable")


def conditions(system, row_indices):
    """Affine sign constraints sufficient to reuse these exact core rows."""
    out, first = {}, {}
    def add(form, s):
        f = normal_form(form)
        if f is None:
            assert (form[2] > 0) - (form[2] < 0) == s
            return
        sign = s if (form[0] or form[1]) > 0 else -s
        assert out.setdefault(f,sign) == sign

    for ri in row_indices:
        off = system.offsets[ri]
        for tap,site in zip(OFFSETS,system.rows[ri]):
            form = tuple(u-v for u,v in zip(off,tap))
            add(form,(site>0)-(site<0))
            if site>0:
                prior=first.setdefault(site,form)
                add(tuple(u-v for u,v in zip(form,prior)),0)
    return tuple(sorted(out.items()))


def core_orbit(system, row_indices, case):
    """Cases excluded on the same guard region by signing just the core.

    χ(z) must be +1 where a raw triple is used for the normalized origin,
    and agree across raw triples with the same positive variable. Other
    coincident triples in a target geometry may remain independent in the
    source relaxation. A hypothetical target word gives source letters by
    multiplying its value at each chosen occurrence by χ of the raw triple.
    The tested relations make this assignment consistent. Every selected
    equation changes by its common character multiplier.
    """
    relations, first = set(), {}
    for ri in row_indices:
        off = system.offsets[ri]
        for tap,site in zip(OFFSETS,system.rows[ri]):
            form = tuple(u-v for u,v in zip(off,tap))
            if site == 0:
                relations.add(form)
            elif site>0:
                prior=first.setdefault(site,form)
                relations.add(tuple(u-v for u,v in zip(form,prior)))
    cases = {transform(case,e) for e in product((0,1),repeat=3)
             if all(sum(a*b for a,b in zip(e,r))%2==0 for r in relations)}
    return tuple(sorted(cases))


if __name__ == "__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("radius",type=int)
    cli.add_argument("--vertices",nargs="+")
    cli.add_argument("--case",nargs=4,type=int,default=CASES[0])
    cli.add_argument("--seconds",type=int,default=0)
    args=cli.parse_args()
    vertices = [tuple(map(int,s.split(","))) for s in args.vertices] if args.vertices else EXAMPLE
    system=build(args.radius,vertices)
    status,rows=solve_core(system,tuple(args.case),cadical(),args.seconds)
    print(status)
    if status=="UNSAT":
        print("rows",len(rows),[system.offsets[i] for i in rows])
        print("conditions",conditions(system,rows))
