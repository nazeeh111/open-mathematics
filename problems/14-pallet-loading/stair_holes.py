"""The four arms meet only at corners and jointly surround a missing component."""
from stair_reader import points,tile,domain
from itertools import chain
F=set(chain.from_iterable(points(t) for t in [(0,-2,3,2),(0,3,3,2),(-2,0,2,3),(3,0,2,3)]))
if domain(F):raise ArithmeticError('global hole undetected')
try:T=tile(F,2,3)
except ValueError:
    print('Global hole rejected.')
else:raise ArithmeticError(('tile accepted global hole',T))
far=2**300
G=set(points((0,0,2,3))) | set(points((far,far,3,2)))
if len(tile(G,2,3))!=2:raise ArithmeticError('separate components')
print('Distant input groups preserved.')
