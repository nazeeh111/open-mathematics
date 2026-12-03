"""Build both parity aggregates from sources with the pinned Lean toolchain."""
import os
from pathlib import Path
import subprocess
import tempfile

src = Path(__file__).resolve().parent
done = set()


def build(name, out):
    if name in done:
        return
    rel = Path(*name.split('.'))
    source = (src / rel).with_suffix('.lean')
    for line in source.read_text().splitlines():
        if line.startswith('import '):
            for dep in line.split()[1:]:
                if (src / Path(*dep.split('.'))).with_suffix('.lean').is_file():
                    build(dep, out)
    target = (out / rel).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['lean', '-DwarningAsError=true', '-o', target, source],
                   cwd=src, env={**os.environ, 'LEAN_PATH': str(out)}, check=True)
    done.add(name)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        for family in ('Complementary', 'Repeating'):
            build('HalfReflection164' + family + 'Parity', Path(directory))
