"""Emit Lean data and ordinary proof terms from a candidate certificate."""
import gzip
import sys
from pathlib import Path


def initial():
    lo = [-2**20]*20
    lo[0], lo[1] = 2**20, 770048
    for i in [2, 3, 4, 7]:
        lo[i] = 0
    return [lo, [2**20]*20, [True, True]+[False]*18, [False]*20]


def domain(state):
    def array(a):
        return "![" + ",".join(str(v).lower() for v in a) + "]"
    return "⟨" + ",".join(map(array, state)) + "⟩"


def combination(xs):
    if not xs or len(xs) % 3:
        raise ValueError("expected triples")
    return '(rows% "' + ' '.join(map(str, xs)) + '")'


def read(lines):
    def get():
        op, *args = next(lines).split()
        return op, list(map(int, args))

    def node():
        op, x = get()
        if op == 'L':
            return [1, 'leaf', combination(x), [], []]
        if op == 'B':
            terms, edits = [], []
            while op == 'B':
                i, h, m, *w = x
                terms.append(f"(⟨{i},{str(bool(h)).lower()},({m})⟩,{combination(w)})")
                edits.append((h, i, m))
                op, x = get()
            if op != 'E' or x:
                raise ValueError('unterminated batch')
            child = node()
            return [len(terms)+child[0], 'tighten', '['+',\n'.join(terms)+']', [edits], [child]]
        if op == 'S':
            i, m = x
            k, a = 'split', f'{i} ({m})'
            edits = [[(1, i, m)], [(0, i, m)]]
        elif op == 'A':
            i, = x
            k, a = 'cases', str(i)
            edits = [[(2, i, True)], [(3, i, True)]]
        else:
            raise ValueError(op)
        l, r = node(), node()
        return [l[0]+r[0], k, a, edits, [l, r]]

    result = node()
    if next(lines, None) is not None:
        raise ValueError('trailing data')
    return result


def expression(node):
    _, op, args, _, children = node
    return "(."+op+" "+args+"".join(" "+expression(c) for c in children)+")"


HEADER = """namespace GTZ.Cert
set_option maxRecDepth 65536
set_option maxHeartbeats 0
"""
END = "end GTZ.Cert\n"


class Export:
    """Bound the size of individual files and reductions.

    Each file proves a theorem about an explicit domain. Child domain
    equality is always checked in Lean, including after a batch update.
    """
    def __init__(self, dest, *, check=False):
        self.dest = dest
        self.check = check
        if not check:
            dest.mkdir(parents=True, exist_ok=True)
        self.modules = []
        self.count = 0
        self.parts = 0

    def put(self, name, text):
        path = self.dest/name
        if self.check:
            if path.read_bytes() != text.encode("utf-8"):
                raise ValueError(f"changed Lean module {path}")
        else:
            path.write_bytes(text.encode("utf-8"))

    def module(self, node, state):
        name = f"Block{len(self.modules):05d}"
        self.modules.append(name)
        deps, text = [], []
        start = "initial" if len(self.modules) == 1 else domain(state)
        text.append(f"noncomputable def start : Domain := {start}\n")

        def compile_node(t, s, x, is_root=False):
            size, op, args, edits, children = t
            self.count += 1
            i = self.count
            out = f"closed{i}"
            if not is_root and id(t) in self.separate:
                child, application = self.module(t, s)
                deps.append((child, application))
                return f"(link (x := {x}) (y := {domain(s)}) h{child} (by decide +kernel))"
            if size <= 20 or op == 'leaf':
                text.append(f"noncomputable def t{i} : Tree := {expression(t)}\n"
                            f"theorem {out} : Closed {x} := sound t{i} (by decide +kernel)\n")
                self.parts += 1
                return out
            if op == 'tighten':
                text.append(f"noncomputable def b{i} : Batch := {args}\n")
                doms = [f"update {x} b{i}"]
            elif op == 'split':
                k, m = args.split()
                doms = [f"Cut.apply ⟨{k},{b},{m}⟩ {x}" for b in ('true','false')]
            else:
                doms = [f"{f} {x} {args}" for f in ('assumeScore','assumeBoth')]
            proofs = []
            for j, c in enumerate(children):
                nxt = [a.copy() for a in s]
                for u, k, v in edits[j]:
                    nxt[u][k] = v
                y = f"x{i}_{j}"
                text.append(f"noncomputable def {y} : Domain := {doms[j]}\n")
                proofs.append(compile_node(c, nxt, y))
            if op == 'tighten':
                return f"(tighten (x := {x}) (b := b{i}) (by decide +kernel) {proofs[0]})"
            link = 'branch' if op == 'split' else 'alternatives'
            return f"({link} (x := {x}) {args} {proofs[0]} {proofs[1]})"

        answer = compile_node(node, state, 'start', True)
        params = []
        for c, _ in deps:
            params.append(f"(h{c} : Closed {self.starts[c]})")
        self.starts[name] = start
        proof = f"theorem result {' '.join(params)} : Closed start :=\n  {answer}\n"
        imports = ''.join(f"import GTZ.Generated.{c}\n" for c, _ in deps)
        args = ''.join(' '+arg for _, arg in deps)
        proof += f"theorem solved : Closed start := result{args}\n"
        src = (imports+"import GTZ.ReadRows\nimport GTZ.Link\n"+HEADER+f"namespace {name}\n"
               + ''.join(text)+proof+f"end {name}\n"+END)
        self.put(name+'.lean', src)
        return name, name+'.solved'

    def write(self, tree):
        self.starts = {}
        self.separate = set()

        def partition(t):
            n = max(1, t[0]-sum(c[0] for c in t[4]))
            for child in t[4]:
                k = partition(child)
                if k >= 160:
                    self.separate.add(id(child))
                    n += 4  # Check both the link and the parameter domain.
                else:
                    n += k
            return n

        partition(tree)
        first, result = self.module(tree, initial())
        imports = f"import GTZ.Generated.{first}\n"
        root = f"theorem root : Closed initial :=\n  {result}\n"
        self.put('Root.lean', imports+HEADER+root+END)
        if self.check and set(self.dest.glob('*.lean')) != {
                self.dest/(n+'.lean') for n in self.modules+['Root']}:
            raise ValueError("unexpected files in generated modules")
        print(f"{tree[0]} combinations, {self.parts} subtrees, {len(self.modules)} modules")

def main():
    base=Path(__file__).resolve().parent
    check = sys.argv[1:] == ['--check']
    source=Path(sys.argv[1]) if not check and len(sys.argv)>1 else base/'cover.txt.gz'
    target=Path(sys.argv[2]) if len(sys.argv)>2 else base.parent/'lean/GTZ/Generated'
    with (gzip.open if source.suffix=='.gz' else open)(source,'rt',encoding='ascii') as f:
        tree=read(f)
    Export(target, check=check).write(tree)

if __name__=='__main__':
    main()
