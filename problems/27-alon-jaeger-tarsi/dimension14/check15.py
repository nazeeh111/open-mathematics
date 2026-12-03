"""Check exact rational arrays for the strengthened order-fifteen relaxation."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json
import sys
from verify_cross14 import inventory,kraw


def check(path, optional_filter=True):
    n=15
    data=json.loads(Path(path).read_text())
    tables=[]
    totals=[]
    for side,name in enumerate(('W','V')):
        table=[[Fraction(z) for z in row] for row in data[name]]
        if len(table)!=n+1 or any(len(row)!=n+1 for row in table):
            raise ValueError('Table size')
        for i,row in enumerate(table):
            if min(row)<0 or row[0]!=int(i==0) or sum(row)!=comb(n,i)*4**i:
                raise ValueError('Margin')
            for j,z in enumerate(row):
                if z!=table[j][i]:raise ValueError('Symmetry')
                if i and j and z and (
                    (side==0 and (i+j<=6 or i==j==n)) or
                    (side==1 and (max(i,j)<=2 or sorted((i,j))==[1,3]))
                ):raise ValueError('Support')
        tables.append(table)
        total=0
        end=[0]*(n+1)
        mix=[0]*(n+1)
        tallies={}
        for *h,number in data['profiles'][name]:
            count=Fraction(number)
            z,s,t,*rs=h
            if count<0 or len(rs)!=4 or min(h)<0 or sum(h)!=n or s>t or rs!=sorted(rs):
                raise ValueError('Bad profile')
            ends=(n-z-s,n-z-t); mids=[n-z-x for x in rs]
            if min(ends+tuple(mids))<=0:raise ValueError('Dependence')
            if side and n-z<5:raise ValueError('Small dual plane')
            if side and optional_filter and n-z==5 and ends.count(4)+mids.count(3)==2:
                raise ValueError('Optional dual filter')
            if side==0 and any(w==5 and (s,t,*sorted(rs[:i]+rs[i+1:]))!=(0,4,0,0,1)
                                 for i,w in enumerate(mids)):
                raise ValueError('Primal signature')
            total+=count
            for w in ends:end[w]+=count
            for w in mids:mix[w]+=count
            for key,c in inventory(h,bool(side)).items():
                tallies[key]=tallies.get(key,0)+count*c
        if total!=comb(n,2):raise ValueError('Pair total')
        for i in range(1,n+1):
            if 4*end[i]!=(n-1)*table[1][i] or 4*mix[i]!=table[2][i]:raise ValueError('Profile moments')
        totals.append(tallies)
    if totals[0]!=totals[1]:raise ValueError('Transposed submatrix inventories')
    W,V=tables
    K=[[kraw(n,i,a) for a in range(n+1)]for i in range(n+1)]
    for i,j in combinations_with_replacement(range(n+1),2):
        if sum(K[i][a]*K[j][b]*W[a][b] for a in range(n+1)for b in range(n+1))!=5**n*V[i][j]:
            raise ValueError('Transform')
    print('Exact order-15 relaxation feasible with W[15,15]=0; optional union-five filter:',optional_filter)


if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('feasible_cross15.json'),
          '--basic' not in sys.argv[2:])
