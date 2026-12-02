"""Factor the independent Heisenberg central bit through both saved projections."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"elementary"))
from module import load_module
from oracle import LETTERS
from sylow import table
from heisenberg_parity import correction
from project import load, apply

def parity(v):
    return v.bit_count()&1

def main():
    m=load_module();b=m.B
    edge=[[correction(v,table[h][s[0]]) for s in b.gens] for v,h in b.group]
    potential=[0]*len(b.group)
    for target,(source,s) in b.parent.items():
        if target:
            k=LETTERS.index(s)
            potential[target]=potential[source]^edge[source if k<3 else target][k%3]
    values=[]
    for e in b.chords:
        i,k=divmod(e,3)
        values.append(potential[i]^edge[i][k]^potential[b.next[i][k]])
    char=sum(values[k]<<i for i,k in enumerate(m.section))
    assert all(parity(char & p)==v for p,v in zip(m.p,values))
    dim,cols=load();width=m.d*(m.d+1)//2
    target=0
    _,letters=b.traverse(0,"xx")
    for c in letters:target^=m.p[abs(c)-1]
    assert parity(char&target)==1
    diagonal=sum(((char>>j)&1)<<(j*(j+1)//2+j) for j in range(m.d))
    unit={v:i for i,v in enumerate(cols) if v.bit_count()==1}
    out=sum(((diagonal>>unit[1<<i])&1)<<i for i in range(dim))
    assert all(parity(out&col)==((diagonal>>i)&1) for i,col in enumerate(cols))
    print("Heisenberg character factors through all 22529 elementary and",width,"tensor columns.")
    print("Target evaluation = 1; quotient character =",hex(out))

if __name__=="__main__":main()
