"""Run the certificate finder and an independent checker with adverse edits."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run_check(k, n, payload, *, reject=None):
    result = subprocess.run(
        [sys.executable, "-I", "-B", str(HERE/"check_list.py"), str(k), str(n)],
        input=payload, text=True, capture_output=True)
    if reject is not None:
        if result.returncode != 1 or result.stdout or result.stderr.strip() != (
                f"Rejected certificate ({reject})"):
            raise RuntimeError((reject, result))
    elif result.returncode != 0 or result.stderr or not result.stdout.startswith(f"v({k},{n})"):
        raise RuntimeError(result)
    else:
        return result.stdout.strip()


def generate(k, n):
    data = subprocess.check_output(
        ["node", str(HERE/"find.mjs"), str(k), str(n)], text=True)
    print(run_check(k, n, data), flush=True)
    return json.loads(data)


def controls(base):
    bad = deepcopy(base)
    bad["rates"] = ["0"] * len(bad["rates"])
    run_check(2, 6, json.dumps(bad), reject="no supporting tangent for this policy and bound")

    bad = deepcopy(base)
    bad["atoms"] = [[str(4096*36), "576"]]
    run_check(2, 6, json.dumps(bad), reject="longer law does not separate")

    bad = deepcopy(base)
    bad["atoms"][0][1] = "2"
    run_check(2, 6, json.dumps(bad), reject="length")

    bad = deepcopy(base)
    bad["bound"] = ["1", "1"]
    run_check(2, 6, json.dumps(bad), reject="no supporting tangent for this policy and bound")

    bad = deepcopy(base)
    bad["rates"][0] = str(4096*6**3+1)
    run_check(2, 6, json.dumps(bad), reject="rate range")

    run_check(2, 7, json.dumps(base), reject="wrong pair")
    run_check(2, 6, '{"k":2,' + json.dumps(base)[1:], reject="duplicate key")

    # A grid-only check with the uncorrected bound fails in Remark 8.5.
    h = 4096*9
    bad = dict(k=1, n=3, bound=["85356", "100000"], rates=["32395"],
               atoms=[[str(x), str(w)] for x, w in (
                   (h*10371//2, 1), (3*h//2, 3455), (h, 3456), (0, 6912))])
    run_check(1, 3, json.dumps(bad), reject="no supporting tangent for this policy and bound")
    bad["bound"] = ["85347", "100000"]
    run_check(1, 3, json.dumps(bad))
    print("Rejected eight alterations and accepted the corrected one-choice bound")


if __name__ == "__main__":
    for horizon in range(2, 7):
        for slots in range(1, horizon):
            cert = generate(slots, horizon)
            if (slots, horizon) == (2, 6):
                saved = cert
    controls(saved)
