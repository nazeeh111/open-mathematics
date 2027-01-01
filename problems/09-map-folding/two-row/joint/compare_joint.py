"""Compare the printed stack definition with the public formal abstract.

Use a completed Open Mathematics Lean 4.19 build and provide an unmodified
checkout of edemaine/lean-mapfolding at REV. Only the geometric definitions
before fixedHeight are imported from that file. The joint repository's
proofs, build system, and machine libraries are not prerequisites here.
"""
from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REV = 'a8e094c1c2a65634d0bfc2f6332c916cdc3f1342'
DIGEST = '1b157bf7bdf84488d6ead24cb1d62f9ddb625d3d9a64cbeb0e34ff49daeee1fb'

# The two names below are absent from the Std-only project. They stand
# for the natural numbers and ordinary injectivity, respectively.
PRELUDE = """import HeightLanguage
notation "ℕ" => Nat
def Function.Injective {α β : Type} (f : α → β) :=
  ∀ ⦃x y⦄, f x=f y → x=y
"""


def definitions(repo):
    path = repo/'MapFolding'/'Abstract.lean'
    raw = path.read_bytes().replace(b'\r\n', b'\n')
    if sha256(raw).hexdigest() != DIGEST:
        raise ValueError(f"Use MapFolding/Abstract.lean from revision {REV}.")
    body = raw.decode('utf-8')
    start = body.index('namespace MapFolding.Abstract')
    stop = body.index('/-- For a fixed height')
    return PRELUDE + body[start:stop] + 'end MapFolding.Abstract\n'


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('joint', type=Path, help='checkout of the joint project')
    ap.add_argument('output', type=Path, help='fresh output directory')
    ap.add_argument('--replay', action='store_true',
                    help='also resubmit the bridge and its dependencies to the kernel')
    args = ap.parse_args()
    source = definitions(args.joint)
    out = args.output.resolve()
    if not os.environ.get('LEAN_PATH'):
        sys.exit('First set LEAN_PATH as in joint-replay.md.')
    search = os.pathsep.join(str(Path(p).resolve()) for p in
                            os.environ['LEAN_PATH'].split(os.pathsep) if p)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(out), search)))
    lean = ['lean', '-j1', '-s', '131072']
    out.mkdir(parents=True)
    for name in ['JointPredicate','PublicSides','PublicStacks','SharedCode','PublicCode']:
        target = out/(name+'.lean')
        if name=='JointPredicate':
            target.write_text(source, encoding='utf-8')
            print('Pinned definition', DIGEST, flush=True)
        else:
            target.write_bytes((HERE/(name+'.lean.in')).read_bytes())
        subprocess.run([*lean, '-DwarningAsError=true', '-o', name+'.olean', target.name],
                       cwd=out, env=env, check=True)
    if args.replay:
        subprocess.run([*lean, '--run', str(ROOT/'lean'/'KernelReplay.lean'), 'PublicCode'],
                       cwd=out, env=env, check=True)


if __name__=='__main__':
    main()
