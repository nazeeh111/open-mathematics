"""Generate the kernel reduction proofs from the integer tiles.

Supply inputs.txt from the four-choice paper and a destination directory.
Re-running this generator needs only the Python standard library.
"""
import sys
from pathlib import Path

def make(line):
    raw = list(map(int, line.split()))
    n, h, d = raw[:3]
    M = n-4
    if len(raw) != 16*M+3:
        raise ValueError('incorrect number of entries')
    it = iter(raw[3:])
    rows = list(zip(it, it, it, it))
    top = {j: u for j, p, u, e in rows}
    if sorted(top) != list(range(1, 4*M+1)):
        raise ValueError('invalid set of tags')
    items = []
    left = 0
    for j, right, u, e in rows:
        take = 0 if j <= M else top[j-M]
        prev = d if j == 1 else 2*d if j == M+1 else 3*d if j == 2*M+1 else 4*d if j == 3*M+1 else top[j-1]
        items.append(((j-1)//M+1,left, right, u, take, prev, e))
        left = right
    return (n, h, left, d, top[M], top[2*M], top[3*M]), items


HEADER = """namespace Prophet58.Quart

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""
END = '\nend Prophet58.Quart\n'


def render(file):
    data = [make(line) for line in file.read_text().splitlines()]
    if [t[0][0] for t in data] != list(range(5, 120)):
        raise ValueError('incorrect horizon sequence')
    values = ',\n  '.join(str(t[0][1]) for t in data)
    yield 'QuartIndex', ('import Prophet58.QuartTest\n\n' + HEADER
        + '\nprivate def targets : List ℕ := [\n  ' + values + ']\n'
        + """
def nominal (m : ℕ) : ℕ := targets[m]?.getD 0

def certified (m : ℕ) : Prop :=
  ∃ p d x y z vs, verify m (nominal m) p d x y z vs = true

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
        if width+len(item[1]) > 3800:
            groups.append(current)
            current, width = [], 0
        current.append(item)
        width += len(item[1])
    groups.append(current)
    names = []
    claims = []
    for i, group in enumerate(groups):
        name = f'QuartData{i:02d}'
        content = ['import Prophet58.QuartIndex\n\n' + HEADER]
        ns = []
        for (n, h, f, d, x, y, z), tiles in group:
            e = ',\n'.join('  (' + str(t[0])+',⟨' + ','.join(map(str, t[1:])) + '⟩)' for t in tiles)
            ns.append(n-5)
            content.append(f"""
private def tiles{n} : List Record := [
{e}]

private theorem at{n} : certified {n-5} := by
  refine ⟨{f}, {d}, {x}, {y}, {z}, tiles{n}, ?_⟩
  decide +kernel
""")
        label = f'checked{i:02d}'
        proof = stack([f'(single at{j+5})' for j in ns])
        content.append(f'\ntheorem {label} : covers {ns[0]} {ns[-1]} :=\n  {proof}\n')
        content.append(END)
        names.append(name)
        claims.append(label)
        yield name, ''.join(content)
    yield 'QuartData', ('\n'.join('import Prophet58.' + s for s in names) + '\n\n'
        + 'namespace Prophet58.Quart\n\ntheorem checked : covers 0 114 :=\n  '
        + stack(claims) + '\n' + END)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('Expected a path to inputs.txt and a target directory')
    dst = Path(sys.argv[2])
    dst.mkdir(parents=True, exist_ok=True)
    for name, data in render(Path(sys.argv[1])):
        (dst/(name+'.lean')).write_text(data)
