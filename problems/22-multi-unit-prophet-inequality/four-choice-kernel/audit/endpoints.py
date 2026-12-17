"""Test both displacement endpoints at the first time step."""
from pathlib import Path
from runpy import run_path

def run(profile):
    s = run_path(str(profile))
    D, G, H = s['D'], s['G'], s['H']
    require, enough, get = s['require'], s['enough'], s['get']
    grids = s['grids']()
    a, b = next(grids), next(grids)
    require(get(a, 1, 41+H)*4 == D and get(a, 2, 41) == 0, 'shift')
    require(get(a, 1, 41) == get(a, 2, 41), 'unshifted')
    require(get(a, 1, 48)+9*(D//H) == 9*D//16, 'continuation')
    i, j, p = 37, 2, 991514534
    require(get(b,j,i)-get(a,j,i) == 1625658957, 'full value')
    trial = [v[:] for v in b]
    trial[j][i] = get(a,j,i)+p
    require(2*get(trial,j,i+1) <= get(trial,j,i)+get(trial,j,i+2), 'convexity')
    z, g = s['jump'](s['node'](0,j,i))
    require(g == G and z == 0, 'jump')
    for u in (a,trial):
        value = get(u,j-1,i)+H*get(u,j,i+1)+p-(1+H)*get(u,j,i)
        require(enough(G*value,p),'upper displacement')
    value = get(trial,j-1,i+H)-get(trial,j,i)+p
    require(not enough(G*value,p),'zero displacement')
    print('Height at 57 equals 1/4 at width 96, 9/16 at width 48')
    print('Trial increment',p,'passes both upper displacements and local convexity')
    print('Rejected at zero displacement at time 1, slot 2, position 37')

if __name__ == '__main__':
    run(Path(__file__).resolve().parents[1]/'anc/profile.py')
