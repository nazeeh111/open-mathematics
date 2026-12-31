"""Local regression at the first neighbour of the leftmost knot, plan 4444."""
from fractions import Fraction
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def positive():
    """Thirteen consecutive free passes have a strictly positive payoff."""
    p = Fraction(843165675, 1 << 30)
    floors = [13400, 12151, 10946, 9785, 8668, 7595, 6567,
              5584, 4645, 3752, 2904, 2103, 1349, 645]
    values = [Fraction(x, 3000) for x in floors]
    if values[0] != 13 - Fraction(128, 15):
        raise ArithmeticError("initial coordinate")
    for y, z in zip(values, values[1:]):
        w = (y - (1-p)*(1+z))/p
        if w <= 0 or (w/60)**60 < (z/59)**59:
            raise ArithmeticError((y, z))
    return (1-p)**13 * values[-1]


# Inject a read-only observer where the recurrence reads its current column.
OBSERVE = """
                if(i==-J+1 && (b==12 || b==13)){
                    require(J==126 && n==1 && rule->li==2, "wrong stencil");
                    require(rule->s0>0 && rule->s1>0, "unused coefficients");
                    cerr<<b<<" "<<out[C-J]<<" "<<p[-2]<<" "<<p[-3]<<" "<<best<<"\\n";
                    require(p[-2]==out[C-J] && p[-3]==out[C-J], "stale left extension");
                }
"""
PLAN = "142 157 59 60 15 130 1 0 843165675 0"
ANCHOR = "for(int j=0;j<n;j++)best=max(best,rule[j].next(p,before));"


def test(source, plans):
    if plans.read_text().splitlines()[4443].split() != PLAN.split():
        raise ArithmeticError("unexpected plan on line 4444")
    code = source.read_text()
    if code.count(ANCHOR) != 1:
        raise ArithmeticError("cannot locate the selection test")
    with tempfile.TemporaryDirectory() as tmp:
        name = Path(tmp) / "edge.cpp"
        exe = Path(tmp) / "edge"
        name.write_text(code.replace(ANCHOR, ANCHOR+OBSERVE))
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
                        "-Wall", "-Wextra", "-ffp-contract=off",
                        "-fsanitize=signed-integer-overflow,shift",
                        "-fno-sanitize-recover=all", name, "-o", exe], check=True)
        run = subprocess.run([exe], input=PLAN+"\n", capture_output=True, text=True)
        print("passes, edge, first read, second read, result")
        print(run.stderr, end="")
        if run.returncode != 0:
            raise ArithmeticError("failed local regression")
        rows = [list(map(int, line.split())) for line in run.stderr.splitlines()]
        if len(rows) != 2 or rows[0] != [12, 3, 3, 3, 4] or rows[1][0] != 13:
            raise ArithmeticError(rows)
        if rows[1][2] <= 0 or rows[1][3] <= 0:
            raise ArithmeticError("a strictly positive entry was lost")
        if run.stdout.split() != "1 70908818375968 69841064558592 0".split():
            raise ArithmeticError(run.stdout)
        print("Root on plan 4444", *run.stdout.split()[1:])


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    if len(sys.argv) > 3:
        raise SystemExit("Use edge.py [path/to/rectangles.txt [path/to/rect.cpp]]")
    src = Path(sys.argv[2]) if len(sys.argv) > 2 else here / "rect.cpp"
    data = Path(sys.argv[1]) if len(sys.argv) > 1 else here.parent / "rectangles.txt"
    print("Exact lower bound on U_13(13-128/15)", positive(), flush=True)
    test(src, data)
