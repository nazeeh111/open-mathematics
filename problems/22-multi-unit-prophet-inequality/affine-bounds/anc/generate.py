"""Generate the exact natural-number statements for the grid certificates.

Run in a directory containing grid.py and plan.txt. Every verification
condition exposed here is also evaluated by the Lean kernel.
"""
from pathlib import Path
from runpy import run_path
from math import comb, isqrt
import sys

HERE = Path(__file__).resolve().parent
source = run_path(str(HERE/'grid.py'))
P, S, T, require, terms, pack = (source[k] for k in
    ('P', 'S', 'T', 'require', 'terms', 'pack'))


def floor(M, k):
    if M == 2:
        return 141000000000
    if M == 3:
        return 197660000000
    b = 15015*k*M*(k+M)-1500*M*M-10000*k*M-10300*k*k
    require(b > 0, 'coefficient')
    r = 11750*k*M*M
    den = 100000*k*M*(k+M)
    return (r*S+isqrt((b*S)**2*k*M//(k+M)))//den


def legal(M, k, j, q, cap):
    require(M >= 2 and 1 <= k and (j == 0 or k <= j), 'capacity interval')
    if M >= 4:
        c = 15015*k*M*(k+M)-1500*M*M-10000*k*M-10300*k*k
        base = max(0, 100000*k*M*(k+M)*cap-11750*k*M*M*S)
        require(c >= 0 and base**2*(k+M) <= (c*S)**2*k*M, 'margin test')
    if j == 0:
        require(q == P, 'unbounded line')
        return
    # The complementary beta tail, written as a negative binomial sum.
    N = j+M
    s = sum(comb(j+i-1, i)*(P-q)**i*P**(M-i) for i in range(M+1))
    tail = P**N-q**j*s
    require(0 <= tail and M*S*tail <= cap*P**N, 'price test')


def from_plan():
    plan = [tuple(map(int, line.split())) for line in (HERE/'plan.txt').read_text().splitlines()]
    for M in range(2, 13):
        group = [(k,j) for m,k,j,r,a,q in plan if m == M]
        first = 1 if M == 2 else (2 if M == 3 else 4)
        require(group[0][0] == first and group[-1][1] == 0, 'endpoints')
        require(all(j+1 == l for (_, j), (l, _) in zip(group, group[1:])), 'consecutive')
    return plan


def line(idx, entry, audit=False):
    M, k, j, R, a, q = entry
    choice = f'block{idx:03}'
    g, cols = terms(M, R, a, q)
    cap = floor(M, k)
    legal(M, k, j, q, cap)
    upper = cols[-1][-1]
    if audit:
        print('row', idx, M, k, j, R, a, q, cap, upper, cap-upper, flush=True)
    require(upper <= cap, 'grid above budget in '+choice)
    fields = ',\n    '.join(hex(pack(u)) for u in cols)
    s = (f'private def {choice} : Data :=\n'
         f'  ⟨{M-1}, {R}, {a}, {q},\n'
         f'   {hex(pack(g))},\n   [{fields}]⟩\n\n'
         f'theorem grid{idx:03} : ∃ d : Data, d.n = {M-1} ∧ d.q = {q} ∧\n'
         f'    d.certificate = true ∧ d.root ≤ {cap} :=\n'
         f'  ⟨{choice},rfl,rfl,by decide +kernel,by decide +kernel⟩\n')
    return (M-1)*len(g), s


def render(audit=False, upper=5000):
    groups = []
    size = 0
    total = 0
    for idx, entry in enumerate(from_plan()):
        nodes, text = line(idx, entry, audit)
        if not groups or size+nodes > upper:
            groups.append([])
            size = 0
        groups[-1].append(text)
        size += nodes
        total += nodes
    h = ('import Prophet58.AffineTable\n\nnamespace Prophet58.Affine.Grid\n'
         'set_option maxHeartbeats 100000000\nset_option maxRecDepth 65536\n\n')
    for j, group in enumerate(groups):
        yield f'AffineData{j:02}', h+'\n'.join(group)+'\nend Prophet58.Affine.Grid\n'
    if audit:
        print('Grid comparisons', total)
        print('Data modules', len(groups))


if __name__ == '__main__':
    if len(sys.argv) > 2:
        raise SystemExit('Usage: python3 generate.py [directory]')
    for name, text in render(True):
        if len(sys.argv) == 2:
            dst = Path(sys.argv[1])
            dst.mkdir(parents=True, exist_ok=True)
            (dst/(name+'.lean')).write_bytes(text.encode('utf-8'))
