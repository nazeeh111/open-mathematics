"""Build the self-contained Lean 4.19.0 proof in dependency order."""
from __future__ import annotations

import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def sources(targets):
    dependencies = {}
    def visit(name):
        if name in dependencies:
            return
        path = HERE / (name.replace('.', '/') + '.lean')
        if not path.is_file():
            raise FileNotFoundError(path)
        imports = re.findall(r'^import ([A-Za-z.0-9_]+)$', path.read_text(), re.M)
        dependencies[name] = [item for item in imports if item not in {'Lean', 'Init', 'Std'}]
        for item in dependencies[name]:
            visit(item)
    for target in targets:
        visit(target)
    return dependencies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2, help='Maximum simultaneous Lean processes')
    parser.add_argument('--build-dir', type=Path, default=Path('build/replay'))
    parser.add_argument('--list', action='store_true', help='Print the dependency graph and exit')
    parser.add_argument('targets', nargs='*', default=['ExactAudit'])
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    dependencies = sources(args.targets)
    if args.list:
        for name, prerequisites in sorted(dependencies.items()):
            print(name, *prerequisites)
        return
    command = ['lean'] if shutil.which('lean') else ['nstack-extra', 'lean']
    version = subprocess.check_output([*command, '--version'], cwd=HERE, text=True)
    if 'version 4.19.0,' not in version:
        raise SystemExit(f'Expected Lean 4.19.0; found {version.strip()}')
    build = (HERE / args.build_dir).resolve()
    build.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(build))
    def compile_module(name):
        relative = Path(*name.split('.'))
        obj = (build / relative).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        # The source path is always relative to the same Lean package root.
        with obj.with_suffix('.log').open('w') as log:
            proc = subprocess.run([*command, '-j2',
                                   '-o', str(obj), str(relative.with_suffix('.lean'))],
                                  cwd=HERE, env=env, stdout=log, stderr=subprocess.STDOUT)
        output = obj.with_suffix('.log').read_text()
        if proc.returncode or 'sorryAx' in output or "declaration uses 'sorry'" in output:
            raise RuntimeError(f'{name} failed\n{output[-3000:]}')
        print(f'Checked {name}', flush=True)
        if name in args.targets:
            for line in output.splitlines():
                if 'depends on axioms' in line:
                    print(line, flush=True)
    pending = set(dependencies)
    done = set()
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        active = {}
        while pending or active:
            ready = sorted(n for n in pending if set(dependencies[n]) <= done)
            for name in ready[:args.jobs - len(active)]:
                pending.remove(name)
                active[pool.submit(compile_module, name)] = name
            if not active:
                raise RuntimeError('Unresolved cyclic imports')
            finished, _ = concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in finished:
                name = active.pop(future)
                future.result()
                done.add(name)


if __name__ == '__main__':
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as failure:
        sys.exit(str(failure))
