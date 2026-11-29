from pathlib import Path
rows=Path('../lower/obstructions.tsv').read_text().splitlines()
def ls(x):return '['+','.join(map(str,x))+']'
out=['import Cuts','namespace Tangrams','def obstructionWords : List (List Nat) := ['+','.join(ls(map(int,r.split('\t')[0])) for r in rows)+']']
for i,r in enumerate(rows):
 s,c,a,b=r.split('\t'); w=list(map(int,s)); cuts=[0]+list(map(int,c.split(',')))+[len(w)]; p=[w[x:y] for x,y in zip(cuts,cuts[1:])]; left=[p[int(j)] for j in a.split(',')]; right=[p[int(j)] for j in b.split(',')]
 out += [f'theorem witness_{i} : CutWitness {ls(w)} 5 := by',f'  refine ⟨{ls(map(ls,p))}, {ls(map(ls,left))}, {ls(map(ls,right))}, ?_, ?_, ?_, ?_, ?_, ?_⟩','  all_goals decide']
out+=['end Tangrams']
Path('Witnesses.lean').write_text('\n'.join(out)+'\n')
