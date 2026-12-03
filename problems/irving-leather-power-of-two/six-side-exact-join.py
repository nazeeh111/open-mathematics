"""Replay the existing chain-specific join with the completed pure-six suffix caps."""
from pathlib import Path
from types import SimpleNamespace
import runpy
import sys

here=Path(__file__).resolve().parent
result=Path(sys.argv[1]) if len(sys.argv)>1 else here/'six-side-exact.txt'
lines=result.read_text().splitlines()
assert lines[0].split()[:2]==['complete','1']
caps={int(s[1]):int(s[7]) for line in lines[1:] if (s:=line.split()) and s[0]=='cost'}
rank_caps={(int(s[1]),int(s[3])):int(s[7]) for line in lines[1:] if (s:=line.split()) and s[0]=='ranked'}
assert min(caps)==8 and len(caps)==max(caps)-7
original=runpy.run_path
base=original(str(here/'paired-survivor.py'))
def load(path,*args,**kwargs):
    data=original(path,*args,**kwargs)
    if Path(path).name!='paired-survivor-chain.py':return data
    old=data['chain_scores']
    def tightened(rows):
        table=old(rows)
        for (v,q,d),score in sorted(table.items()):
            if v==6 and d in caps:
                table[v,q,d]=min(score,caps[d],rank_caps.get((q,d),caps[d]))
                if d==20:
                    print('six score at cost 20, directional rank',q,'old',score,'new',table[v,q,d],flush=True)
        return table
    data['chain_scores']=tightened
    return data
base['run'].__globals__['runpy']=SimpleNamespace(run_path=load)
sys.argv=[sys.argv[0],'--chain'] + (['--quadrant'] if '--quadrant' in sys.argv else []) + (['--pure-four'] if '--pure-four' in sys.argv else [])
base['run']()
