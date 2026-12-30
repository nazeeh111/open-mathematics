"""Validate the records for a split kernel replay before reconstructing their closures.

This is orchestration code. A successful replay record must come from an
observed run of ReplaySelected.lean on the recorded inputs. A user-supplied
log would not be evidence of such a run. The default verifier never reads
records or objects from any earlier invocation.
"""
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess

import verify as v


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


@dataclass(frozen=True)
class Record:
    module: str
    roots: tuple
    transcript: tuple
    pins: tuple

    def check(self):
        require(self.roots and len(set(self.roots)) == len(self.roots), "empty or duplicate roots")
        for path, digest in self.pins:
            require(v.sha(path) == digest, "input changed after replay " + str(path))
        return v.check_replay(self.transcript, self.module, self.roots)


def closure_pins(selected, build, module):
    result = [(selected, v.sha(selected))]
    for name in v.source_order(module):
        for file in (v.HERE/(name + ".lean"), build/(name + ".olean")):
            result.append((file, v.sha(file)))
    return tuple(result)


PROMPT = "Ready for a module and its roots, or done followed by a checked root."


def session_records(lines, targets, inputs):
    """Consume the complete transcript of one fresh, cumulative Std session."""
    v.check_output("\n".join(lines))
    require(targets and len(inputs) == len(targets), "incomplete session")
    require(len({name for name, _ in targets}) == len(targets), "duplicate checkpoint")
    records = []
    cursor = 0
    checked = 0
    for (module, roots), pins in zip(targets, inputs):
        require(lines[cursor:cursor+1] == [PROMPT], "missing replay prompt")
        first = cursor + 1
        cursor = lines.index(PROMPT, first)
        record = Record(module, tuple(roots), tuple(lines[first:cursor]), pins)
        new, size = record.check()
        require(new <= size <= checked + new, "inconsistent session counts")
        checked += new
        records.append(record)
    terminal = v.PREFIX + targets[-1][1][-1]
    require(len(lines) == cursor+3 and lines[-2].startswith(terminal+" uses ") and
            lines[-2] in records[-1].transcript and
            lines[-1] == "Staged kernel replay finished at "+terminal+".", "unconfirmed session")
    return records


def direct_record(lines, targets, inputs):
    """A single invocation without the staged protocol starts from Std."""
    require(len(targets) == len(inputs) == 1, "expected one independent check")
    module, roots = targets[0]
    record = Record(module, tuple(roots), tuple(lines), inputs[0])
    new, size = record.check()
    require(new == size and new > 0, "incomplete direct kernel replay")
    return [record]


def run_direct(cmd, env, selected, targets, build, log):
    """Check one pivot interval with exactly the ordinary verifier."""
    require(len(targets) == 1, "expected one pivot interval")
    module, roots = targets[0]
    before = closure_pins(selected, build, module)
    args = [*cmd, "--run", selected.name, module, *(v.PREFIX+r for r in roots)]
    with log.open("x", encoding="utf-8") as handle:
        subprocess.run(args, env=env, cwd=selected.parent, stdout=handle, stderr=subprocess.STDOUT,
                       check=True)
    lines = log.read_text(encoding="utf-8").splitlines()
    return direct_record(lines, targets, [before])


def run_session(cmd, env, selected, targets, build, log):
    """Recheck all requested roots in one fresh environment before any transfer."""
    before = [closure_pins(selected, build, name) for name, _ in targets]
    commands = [" ".join([m, *(v.PREFIX+r for r in roots)]) for m, roots in targets]
    commands.append("done " + v.PREFIX + targets[-1][1][-1])
    args = [*cmd, "--run", selected.name, "staged"]
    with log.open("x", encoding="utf-8") as handle:
        subprocess.run(args, env=env, cwd=selected.parent, encoding="utf-8",
                       input="\n".join(commands)+"\n", stdout=handle, stderr=subprocess.STDOUT,
                       check=True)
    lines = log.read_text(encoding="utf-8").splitlines()
    return session_records(lines, targets, before)


def checked_request(selected, joined, records, required, fresh, build):
    """Bind all names and all transitive inputs to the prior executions."""
    boundary = "def main (args : List String) : IO Unit := do"
    text = selected.read_text(encoding="utf-8")
    require(text.count(boundary) == 1, "no single verifier entry point")
    prefix = text.partition(boundary)[0]
    require(joined.read_text(encoding="utf-8").startswith(prefix), "different dependency or replay functions")
    require(len(records) >= 2 and len(records) == len(required), "missing replay record")
    require(len({m for m,_ in required}) == len(required), "duplicate replay module")
    lines = []
    for record, (module, roots) in zip(records, required):
        require((record.module, record.roots) == (module, tuple(roots)), "different branch theorem list")
        require(record.pins == closure_pins(selected, build, module), "changed input set for " + module)
        _,total = record.check()
        lines.append(" ".join([module, str(total), *(v.PREFIX+r for r in roots)]))
    require(fresh, "empty list of modules to replay at the join")
    return "\n".join([*lines, "end", " ".join(fresh)]) + "\n"


def check_joined(lines, module, roots, records):
    v.check_output("\n".join(lines))
    retained = [(int(m[1]), int(m[2])) for line in lines
                if (m := re.fullmatch(r"Retained (\d+) previously verified dependencies out of (\d+)\.", line))]
    require(len(retained) == 1, "missing or duplicate transfer summary")
    saved, total = retained[0]
    require(len(lines) > len(records) and
            lines[len(records)] == f"Retained {saved} previously verified dependencies out of {total}.",
            "misplaced transfer summary")
    entries = [(m[1],int(m[2]),int(m[3])) for line in lines if
               (m := re.fullmatch(r"Matched (\S+) closure of (\d+) entries, including (\d+) shared entries\.", line))]
    require([(m,n) for m,n,_ in entries] == [(r.module,r.check()[1]) for r in records],
            "mismatched input closures")
    merged = 0
    for _, size, overlap in entries:
        require(overlap <= min(size, merged), "impossible number of shared declarations")
        merged += size - overlap
    require(retained[0][0] <= merged, "too many reused declarations")
    require(lines[-1] == f"Residual kernel replay checked {module} subject to the driver's prior replay records.",
            "missing closing comparison")
    start = lines.index("Auditing imported theorem bodies in " + module)
    require(start == len(records)+1, "unexpected output before the closing audit")
    added,total = v.check_replay(lines[start:-1], module, roots)
    require(0 < added < total and retained[0] == (total-added,total), "incomplete join")
    return added,total


def run_joint(cmd, env, selected, joined, records, required, fresh, build, module, roots, log):
    """Do not emit a final success marker until after the second input comparison."""
    request = checked_request(selected, joined, records, required, fresh, build)
    pins = (*closure_pins(selected, build, module), (joined,v.sha(joined)))
    args = [*cmd, "--run", joined.name, module, *(v.PREFIX+r for r in roots)]
    with log.open("x", encoding="utf-8") as output:
        subprocess.run(args, env=env, cwd=joined.parent, encoding="utf-8", input=request, stdout=output,
                       stderr=subprocess.STDOUT, check=True)
    require(request == checked_request(selected, joined, records, required, fresh, build),
            "branch records changed during reconstruction")
    for path,digest in pins:
        require(v.sha(path) == digest, "changed input to final replay " + str(path))
    added,total = check_joined(log.read_text(encoding="utf-8").splitlines(),module,roots,records)
    print(f"Checked {added} new dependencies and compared all {total} in {module}.",flush=True)
    return added,total
