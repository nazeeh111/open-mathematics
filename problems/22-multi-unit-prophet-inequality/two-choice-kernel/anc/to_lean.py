"""Generate the kernel reduction proofs from the integer tiles.

Supply inputs.txt from the two-choice paper and a destination directory.
Re-running this generator needs only the Python standard library.
"""
import sys
from pathlib import Path

BASE = 10**16


def make(line):
    raw = list(map(int, line.split()))
    n, h, d = raw[:3]
    M = n-2
    assert len(raw) == 8*M+3
    it = iter(raw[3:])
    rows = list(zip(it, it, it, it))
    top = {j: u for j, p, u, e in rows}
    assert sorted(top) == list(range(1, 2*M+1))
    items = []
    left = 0
    for j, right, u, e in rows:
        take = 0 if j <= M else top[j-M]
        prev = d if j == 1 else 2*d if j == M+1 else top[j-1]
        items.append((left, right, u, take, prev, e))
        left = right
    return (n, h, left, d, top[M]), items


HEADER = """namespace Prophet58.Band

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""
END = '\nend Prophet58.Band\n'


def render(file):
    data = [make(line) for line in file.read_text().splitlines()]
    assert [t[0][0] for t in data] == list(range(5, 256))
    values = ',\n  '.join(str(t[0][1]) for t in data)
    yield 'BandIndex', ('import Prophet58.BandTest\n\n' + HEADER
        + '\nprivate def targets : List ℕ := [0, 0,\n  ' + values + ']\n'
        + """
def nominal (m : ℕ) : ℕ := targets[m]?.getD 0

def certified (m : ℕ) : Prop :=
  ∃ p d x vs, verify m (nominal m) p d x vs = true

def covers (l r : ℕ) := ∀ j, l ≤ j → j ≤ r → certified j

theorem join {l m r : ℕ} (a : covers l m) (b : covers (m+1) r) :
    covers l r := by
  intro j h k
  by_cases z : j ≤ m
  · exact a j h z
  · exact b j (by omega) k

theorem single {m : ℕ} (a : certified m) : covers m m := by
  intro j h k
  rwa [le_antisymm k h]

theorem jumps : (List.range 250).all (fun i =>
    step (i+2) (nominal (i+2)) (nominal (i+3))) = true := by
  decide +kernel

theorem gap {m : ℕ} (ha : 2 ≤ m) (hb : m < 252) :
    step m (nominal m) (nominal (m+1)) = true := by
  have a := List.all_eq_true.mp jumps (m-2) (List.mem_range.mpr (by omega))
  rwa [show m-2+2=m by omega,show m-2+3=m+1 by omega] at a
""" + END)

    def stack(labels):
        if len(labels) == 1:
            return labels[0]
        a = len(labels)//2
        return '(join ' + stack(labels[:a]) + ' ' + stack(labels[a:]) + ')'

    groups = []
    current = []
    width = 0
    for item in data:
        if width+len(item[1]) > 4200:
            groups.append(current)
            current, width = [], 0
        current.append(item)
        width += len(item[1])
    groups.append(current)
    names = []
    claims = []
    for i, group in enumerate(groups):
        name = f'BandData{i:02d}'
        content = ['import Prophet58.BandIndex\n\n' + HEADER]
        ns = []
        for (n, h, f, d, x), tiles in group:
            e = ',\n'.join('  ⟨' + ','.join(map(str, t)) + '⟩' for t in tiles)
            ns.append(n-3)
            content.append(f"""
private def tiles{n} : List Tile := [
{e}]

private theorem at{n} : certified {n-3} := by
  refine ⟨{f}, {d}, {x}, tiles{n}, ?_⟩
  decide +kernel
""")
        label = f'checked{i:02d}'
        proof = stack([f'(single at{j+3})' for j in ns])
        content.append(f'\ntheorem {label} : covers {ns[0]} {ns[-1]} :=\n  {proof}\n')
        content.append(END)
        names.append(name)
        claims.append(label)
        yield name, ''.join(content)
    yield 'BandData', ('\n'.join('import Prophet58.' + s for s in names) + '\n\n'
        + 'namespace Prophet58.Band\n\ntheorem checked : covers 2 252 :=\n  '
        + stack(claims) + '\n' + END)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('Expected a path to inputs.txt and a target directory')
    dst = Path(sys.argv[2])
    dst.mkdir(parents=True, exist_ok=True)
    for name, data in render(Path(sys.argv[1])):
        (dst/(name+'.lean')).write_text(data)
