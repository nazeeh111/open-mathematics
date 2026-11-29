from pathlib import Path
from itertools import permutations
rows=Path('../lower/obstructions.tsv').read_text().splitlines(); obs={r.split('\t')[0]:i for i,r in enumerate(rows)}
def norm(s):
 d={};return ''.join(str(d.setdefault(c,len(d))) for c in s)
def obstruction(p):
 for k in sorted(set(map(len,obs))):
  if k<=len(p) and norm(p[-k:]) in obs:return k,obs[norm(p[-k:])]
nodes=[]
def visit(p):
 idx=len(nodes);nodes.append((p,[]))
 for j in range(min(4,len(set(p))+1)):
  q=p+str(j);hit=obstruction(q)
  nodes[idx][1].append((j,hit if hit else visit(q)))
 return idx
visit('')
def ls(p):return '['+','.join('abcd'[int(c)] for c in p)+']'
out=['import Witnesses','set_option maxRecDepth 10000','set_option maxHeartbeats 2000000','namespace Tangrams']
for idx in reversed(range(len(nodes))):
 p,children=nodes[idx];d=len(p)
 out += [f'theorem node_{idx} {{α : Type}} (a b c d : α)', '    (cover : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d)',f'    (tail : List α) (hlen : tail.length = {32-d}) :',f'    ¬ Avoids ({ls(p)} ++ tail) 5 := by','  cases tail with','  | nil => simp at hlen','  | cons x xs =>','    rcases cover x with hx | hx | hx | hx']
 for j in range(4):
  used=len(set(p)); canonical=min(j,used);item=children[canonical][1];q=p+str(j)
  if isinstance(item,tuple):
   k,wi=item; suf=q[-k:]; unique=list(dict.fromkeys(suf));mapping=[ 'abcd'[int(c)] for c in unique];mapping+=['a']*(4-len(mapping));f='(fun n : Nat => match n with | 0 => '+mapping[0]+' | 1 => '+mapping[1]+' | 2 => '+mapping[2]+' | _ => '+mapping[3]+')'
   out += ['    · subst x', '      intro h',f'      exact h {ls(suf)} ⟨{ls(q[:-k])}, xs, rfl⟩ (by simpa using cut_map {f} witness_{wi})']
  else:
   args=list('abcd');args[canonical],args[j]=args[j],args[canonical]
   out += ['    · subst x', f'      apply node_{item} {" ".join(args)}', '      · intro y','        rcases cover y with h | h | h | h']
   for old in range(4):
    pos=args.index('abcd'[old]);term='Or.inr ('*pos+'Or.inl h'+')'*pos if pos<3 else 'Or.inr (Or.inr (Or.inr h))';out+=['        · exact '+term]
   out+=['      · simpa using hlen']
out+=['end Tangrams'];Path('Tree.lean').write_text('\n'.join(out)+'\n');print(len(nodes),len(out))
