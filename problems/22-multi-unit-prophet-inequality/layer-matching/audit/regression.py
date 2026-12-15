"""Adversarial checks for the layer-matching certificates."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

c = runpy.run_path(str(Path(__file__).resolve().parents[1]/'anc/certify.py'))
test, enclose, check = c['attempt'], c['bracket'], c['require']
k, n, N, j = 2, 3, 5, 2
s = Q(1, 2**(4*j))
coarse = enclose(k, n, N, s, 1)
check(coarse[0] == 0 and coarse[1] == Q(1, 2), 'zero endpoint')
check(test(k, n, N, j, -5) is None, 'retry zero endpoint')
check(test(k, n, N, 16, -5) is not None, 'recovery')
print('Coarse enclosure with zero endpoint rejected and retried')
for k, n, N in [(1, 2, 3), (2, 3, 5), (3, 5, 8), (5, 8, 16)]:
    z = c['certificate'](k, n, N)
    check(z['upper_fraction'] < 1 and z['bellman_fraction'] > 0, 'comparison')
    for a in ('q', 's'):
        v = c['deficit'](k, n, z[a])
        check(c['deficit'](k, N, z[a+'_lo']) < v, 'lower')
        check(c['deficit'](k, N, z[a+'_hi']) >= v, 'upper')
print('Two-sided atom checks on four examples including a longer horizon')
for k, n, N in [(1, 2, 4), (1, 5, 15), (3, 3, 4)]:
    check(c['certificate'](k, n, N) is None, 'universal classification')
print('Grouping and capacity controls passed')
