"""Independent exact arithmetic for the examples and the limits of the bound."""

from fractions import Fraction as Q
from pathlib import Path
from subprocess import check_output
import re
import sys
import tarfile


def reward(n, atoms, counts):
    # When one more reward is available, value changes piecewise linearly.
    # For each pair of slot prices enumerate the possible threshold positions.
    total = Q(sum(counts))
    prev = [Q(0)]*3
    for _ in range(n):
        row = [Q(0)]
        for j in [1, 2]:
            row.append(max(prev[j] + sum(counts[h]*(atoms[h]+prev[j-1]-prev[j])
                                         for h in range(i,len(atoms)))/total
                           for i in range(len(atoms)+1)))
        prev = row

    def bench(x):
        return 2-2*(1-x)**n-n*x*(1-x)**(n-1)

    off = sum((atoms[i]-atoms[i-1])*bench(Q(sum(counts[i:]),total))
              for i in range(1,len(atoms)))
    return prev[2], off, prev[2]/off


def coverage(x, j=2, b=2, first=Q(1,2)):
    if not j:
        return Q(0)
    if not b:
        return j*x
    s = {(2,2):first, (2,1):Q(5,8), (1,2):Q(3,20), (1,1):Q(5,16)}[j,b]
    return min(x,s)+s*coverage(x,j-1,b)+(1-s)*coverage(x,j,b-1)


def slack(x,t):
    f = 4*t-4*t**3+2*t**4
    return coverage(x)-Q(9,10)*(f+(4-12*t*t+8*t**3)*(x-t))


def example(root):
    table = [list(map(Q,x.split())) for x in
             check_output([sys.executable,"-I","-B",str(root/"example.py")],
                          text=True).splitlines()]
    assert len(table)==8
    for l,r,t,u,v in table[:5]:
        assert min(u,v)>=0 and (u,v)==(slack(l,t),slack(r,t))
    for row, x, w in zip(table[5:], ([0,5,7,35],[0,1,2],[0,1,2]),
                         ([8,7,4,1],[1]*3,[1]*3)):
        assert tuple(row[1:])==reward(int(row[0]), x,w)
    print("Three reward pairs and ten tangent differences matched")
    x = Q(1,4)
    low = Q(9,10)*(4*x-4*x**3+2*x**4)
    assert coverage(x, first=Q(3,5)) < low <= coverage(x)
    assert reward(5,[0,5,7,20],[8,7,4,1])[2] >= Q(9,10)
    print("Rejected a cutoff change at four draws and a law change at five")


def margins():
    e = Q(1,60)
    price = Q(14366,100000)+Q(72,1000)*(Q(8,100)+Q(7,2)*e)
    loss = Q(152,1000)+Q(1175,10000)*e
    assert Q(14366,100000)**2 > Q(399,1000)**2*Q(7,54)
    assert Q(25,336)+Q(54,7*1500) < Q(8,100)
    assert Q(15,1000)*e**2+Q(103,187000) < Q(65,100000)
    gap = loss-price-Q(1,10000)
    assert gap == Q(143,600000)
    print("Slack in the last scalar comparison",gap)
    q = Q(1,2)*(1-Q(7,2)*Q(25,1250))
    assert q*q*1250/(4*625)+54*q/(7*625) > Q(8,100)
    print("The 0.08 allowance with this choice of q fails at k=M=1250")


def threshold_cases(root):
    rows = [list(map(int,ln.split()))
            for ln in (root/"bounds.txt").read_text().splitlines()]
    # Here M >= 600*k. Intersect the remaining independent conditions.
    result = {}
    for lo, hi, threshold in rows:
        for k in range(lo, min(1500,hi+1)):
            for m in range(600*k, min(125000,threshold)):
                if k*m < 625*(k+m):
                    result[k] = result.get(k,0)+1
    assert result == {5:2900, 6:1500, 7:500}
    print("Inside the reduction with M >= 600*k", sum(result.values()), result)


def compare_thresholds(root):
    """Read the decision tree from the archive and recover its intervals."""
    package = root.parent/"arxiv.tar.gz"
    if not package.exists():
        package = root.parent/"paper/arxiv.tar.gz"
    with tarfile.open(package, "r:gz") as tar:
        def source(name):
            return tar.extractfile("anc/lean/Prophet58/"+name+".lean").read().decode()
        splice = "def splice (x : ℕ) (a b : ℕ → ℕ) (k : ℕ) := if k ≤ x then a k else b k"
        assert splice in source("DilationCover")
        text = source("DilationBudget")
    values = dict(re.findall(r"^def (rule\d+) : ℕ → ℕ := fun _ => (\d+)$", text, re.M))
    nodes = {name:(int(x),a,b) for name,x,a,b in
             re.findall(r"^def (node\w+) : ℕ → ℕ := splice (\d+) (\w+) (\w+)$", text, re.M)}
    top, = re.findall(r"^def budget := (\w+)$", text, re.M)
    assert (len(nodes),len(values)) == (78,79)

    def decode(name, lo, hi):
        assert lo <= hi
        if name in values:
            yield lo, hi, int(values.pop(name))
        else:
            x,a,b = nodes.pop(name)
            yield from decode(a, lo, x)
            yield from decode(b, x+1, hi)

    intervals = list(decode(top, 5, 2616))
    assert not nodes and not values
    rows = [tuple(map(int,row.split())) for row in (root/"bounds.txt").read_text().splitlines()]
    assert intervals == rows
    print("Matched all 79 intervals to the Lean threshold function for k = 5 through 2616")


def cap_test():
    # Switching p <= 1-q to p <= q in the one-step inequality is false.
    # Both arguments to A_1 lie in the first cell. A_0(z)=z.
    p = q = Q(3,4)
    w = Q(1,4)
    z_power = 12**12*(w/13)**13  # z^12
    assert 0 < z_power < w**12
    assert 1-q < p <= q and w+(1-p) < q
    assert (1-p)**12*z_power > 0
    print("At p = q = 3/4 the left side is positive and the right side is zero")


def obstruction():
    k, M = 5, 3000
    m = M-1
    # At s=1/20 and s=1/8 compare s^(1/m) with rationals by powering.
    assert m**m < 20*(m-1)**m
    assert (5*m)**m > 8*(5*m-11)**m
    slope = min(r*(1-2*r) for r in (Q(1,10),Q(2,5)))
    assert slope == Q(2,25)
    v = slope*(Q(M,8)-Q(M,20)-3)
    d2 = Q(k*M,k+M)
    assert v == Q(444,25)
    assert v*v/(3*v+1) > k > d2
    print("At k=5, M=3000 the variance is at least",v)
    print("Lower bound on four times squared interpolated cost", v*v/(3*v+1))
    print("Upper bound on four times squared calibrated loss", d2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("please enable assertions")
    example(Path(__file__).resolve().parents[1]/"anc")
    margins()
    threshold_cases(Path(__file__).resolve().parents[1]/"anc")
    obstruction()
    compare_thresholds(Path(__file__).resolve().parents[1]/"anc")
    cap_test()
