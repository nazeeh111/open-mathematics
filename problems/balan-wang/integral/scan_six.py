"""Compile a second algorithm and enumerate all 185,250,786 six-row minors."""
from pathlib import Path
from math import comb
from itertools import combinations
from tempfile import TemporaryDirectory
import json
import random
import subprocess
from audit import det,check


HERE = Path(__file__).resolve().parent


def run(binary,a):
    text = str(len(a))+"\n"+"\n".join(" ".join(map(str,v)) for v in a)+"\n"
    cmd = subprocess.run([binary],text=True,input=text,capture_output=True,check=True)
    return tuple(map(int,cmd.stdout.split()))


def direct(a):
    vals = [abs(det(rows)) for rows in combinations(a,6)]
    return len(vals),vals.count(0),min(vals),max(vals),vals.count(1),vals.count(max(vals))


def main():
    data = json.loads((HERE/"records/r6-h10000000000002027.json").read_text())
    a = data["rows"]
    h = 10**16+2027
    check(data["height"]==h and len(a)==74 and
          all(len(v)==6 and all(type(x) is int and abs(x)<=1000 for x in v) for v in a),"input")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"all_six"
        subprocess.run(["c++","-std=c++17","-O3",str(HERE/"all_six.cpp"),"-o",str(exe)],check=True)
        rng = random.Random(10116)
        for subset in [a[:10],a[-12:],a[:7]+a[:6],
                       [[rng.randrange(-1000,1001) for _ in range(6)] for _ in range(14)],
                       [[int(i==j) for i in range(6)] for j in range(6)]]:
            check(run(exe,subset)==direct(subset),"Laplace cross-check")
        result = run(exe,a)
    count,zeros,minimum,maximum,ones,peaks = result
    check(result[:4]==(comb(74,6),0,1,h) and ones==192 and peaks==1,"extremes")
    print(f"Checked {count} blocks. Zeros {zeros}, minimum {minimum} ({ones} times),",
          f"maximum {maximum} ({peaks} time).")


if __name__=="__main__":
    main()
