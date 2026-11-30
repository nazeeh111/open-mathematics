"""Export vertical CFK columns of the explicit covering knot over F2."""
import argparse
import json
from pathlib import Path
from spherogram import Link

HERE=Path(__file__).resolve().parent

def source():
    link=Link(json.loads((HERE.parent/'caps'/'lift-pd.json').read_text()))
    floer=link.knot_floer_homology(complex=True)
    gradings=floer['generators']
    assert floer['modulus']==2 and sorted(gradings)==list(range(len(gradings)))
    columns=[[] for _ in gradings]
    for (i,j),value in floer['differentials'].items():
        if value%2 and gradings[i][1]==gradings[j][1]+1:
            assert gradings[j][0]<=gradings[i][0]
            columns[i].append(j)
    rows=[]
    for i,col in enumerate(columns):
        a,m=gradings[i]
        rows.append(f'  ({a}, {m}, {sorted(col,reverse=True)})')
    return ('import Std\n\nnamespace LiftData\n\n'
            '/-- (Alexander degree, Maslov degree, vertical differential support). -/\n'
            'def generators : List (Int × Int × List Nat) := [\n'
            +',\n'.join(rows)+'\n]\n\nend LiftData\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    path=HERE/'LiftData.lean'
    expected=source()
    if args.write:
        path.write_text(expected)
    else:
        assert path.read_text()==expected
        print('LiftData.lean matches the vertical complex from lift-pd.json.')
