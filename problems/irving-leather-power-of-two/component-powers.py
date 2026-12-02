"""Replay the seven-person chain certificate and component-product bounds."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import runpy
import subprocess

HERE = Path(__file__).resolve().parent


def seven_bound():
    # The chain support threshold for six rotations uses this separate finite lemma.
    chain_counts = runpy.run_path(str(HERE / 'sparse-width3.py'))['four_person_chains']()
    tested = nodes = 0
    with TemporaryDirectory(dir=HERE) as tmp:
        source = Path(tmp) / 'seven.cpp'
        binary = Path(tmp) / 'seven'
        subprocess.run(['patch', '-s', '-o', str(source), str(HERE / 'sparse-width3.cpp'),
                        str(HERE / 'component-powers-seven.patch')], check=True)
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', str(source),
                        '-o', str(binary)], check=True)
        for rotations in range(22):
            for lengths in combinations_with_replacement(range(1, rotations+1), 3):
                if sum(lengths) != rotations or prod(x+1 for x in lengths) <= 131:
                    continue
                replay = subprocess.run([str(binary), '131', *map(str, lengths)],
                                        text=True, check=True, capture_output=True)
                outcome, visits, residual = replay.stdout.split()
                assert (outcome, residual) == ('pass', '0'), (lengths, replay.stdout)
                nodes += int(visits)
                tested += 1
    print('Four-person chain prefixes:', *chain_counts)
    print('Seven-person cap 131: chain triples checked', tested, 'branch nodes', nodes)


def exp_floor(x):
    """Bound the tail after degree 64 by a geometric series."""
    term = total = Fraction(1)
    for j in range(1, 65):
        term *= x / j
        total += term
    assert x < 66
    upper = total + (term*x/65) / (1-x/66)
    floor = int(total)
    assert upper < floor+1
    return floor


def partition_bound(caps, n):
    best = [(1, ())]
    for total in range(1, n+1):
        best.append(max((caps[j]*best[total-j][0], (j,)+best[total-j][1])
                        for j in range(1, min(len(caps)-1, total)+1)))
    return best[n]


def main():
    seven_bound()
    # Ghorbani and Mnich, Table 2, first ten weights multiplied by 10^12.
    h = [346573640280, 156726247027, 99061162159, 68322728671, 49770893583,
         37763080994, 29565950277, 23740554322, 19459568288, 16264151541]
    degree = {n: exp_floor(Fraction(n*sum(h[:n-1]), 10**12)) for n in [7, 9, 10, 11]}
    print('Finite-degree bounds:', degree)
    a4 = 3*268**2-2*10**4
    baseline = [1, 1, 2, 3, 10, 16, 48, degree[7], 394]
    assert all(b**16 < a4**j for j, b in enumerate(baseline) if j)
    print('All eight component-size power inequalities pass; a4 =', a4)
    caps = baseline.copy()
    caps[7] = 131
    caps.extend(degree[n] for n in [9, 10, 11])
    value, partition = partition_bound(caps, 16)
    assert value < a4
    print('Size 16, parts at most 11:', value, 'maximizing bound partition', partition)
    a = [1, 2]
    for _ in range(2, 8):
        a.append(3*a[-1]**2 - 2*a[-2]**4)
    nine = caps[:10]
    for k in (4, 5, 6):
        value, partition = partition_bound(nine, 2**k)
        assert value < a[k]
        print('Nine-person component cap at size', 2**k, ':', value, '<', a[k], partition)
    assert all(b**128 < a[7]**j for j, b in enumerate(nine) if j)
    print('All nine component-size power inequalities pass at size 128.')


if __name__ == '__main__':
    main()
