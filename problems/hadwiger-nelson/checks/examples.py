"""Expand the small quotient tables into independent Lean kernel witnesses.

The n=420 witness already occurs in Sharp.lean. This file uses no solver.
Run python3 -B checks/examples.py > lean/Examples.lean.
"""
from pathlib import Path
import json
from sizes import SIZES, check_action

head="""import Sharp

/-!
Explicit finite actions attaining all 22 orbit sizes in the paper.
Run checks/examples.py to reconstruct these tables from checks/sizes.json.
The kernel checks the identities and the strictly decreasing parent index.
The exclusion of the other sizes is a separate argument.
-/
namespace PlaneSix.Examples
open Function

def Realized (n : ℕ) := ∃ r s : Fin n → Fin n,
    (∀ x, r^[10] x=x) ∧ Involutive s ∧ (∀ x, (r ∘ s)^[3] x=x) ∧
    (∀ x, r^[5] x=x ∨ r^[5] (s x)=s x) ∧ ∃ a, Darts.Connected r s a

private def entry {n : ℕ} [NeZero n] (t : List (List Nat)) (i : Fin n) : Fin n :=
  let z := (t.getD (i.val/16) []).getD (i.val%16) 0
  ⟨z%n,Nat.mod_lt _ (NeZero.pos _)⟩

private def Good {n : ℕ} [NeZero n] (r s parent : Fin n → Fin n) : Prop :=
  ∀ i, r^[10] i=i ∧ s (s i)=i ∧ (r ∘ s)^[3] i=i ∧
       (r^[5] i=i ∨ r^[5] (s i)=s i) ∧
       (i=0 ∨ ((parent i).val < i.val ∧ (i=r (parent i) ∨ i=s (parent i))))

private theorem realize {n : ℕ} [NeZero n] (r s parent : Fin n → Fin n)
    (h : Good r s parent) : Realized n := by
  refine ⟨r,s,fun i => (h i).1,fun i => (h i).2.1,
    fun i => (h i).2.2.1,fun i => (h i).2.2.2.1,0,?_⟩
  intro i
  induction i using WellFounded.induction (measure (fun u : Fin n => u.val)).wf with
  | h i ih =>
    rcases (h i).2.2.2.2 with eq|⟨smaller,step⟩
    · rw [eq]
    · exact (ih (parent i) smaller).tail step

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
"""


def main():
    tables=json.loads(Path(__file__).with_name('sizes.json').read_text())['orbits']
    print(head)
    for n in SIZES:
        if n==420:
            continue
        row=tables[str(n)]
        assert check_action(row['turn'],row['cross'])==(row['turn'],row['cross'],row['parent'])
        for alias,name in [('r','turn'),('s','cross'),('p','parent')]:
            print('private def '+alias+str(n)+' : Fin '+str(n)+' → Fin '+str(n)+' := entry [')
            for i in range(0,n,16):
                print('  '+str(row[name][i:i+16])+(',' if i+16<n else ']'))
        print(f'theorem example{n} : Realized {n} := realize r{n} s{n} p{n} (by unfold Good; decide +kernel)\n')
    print("""theorem example420 : Realized 420 := by
  obtain ⟨r,s,h,g,t,c,d⟩ := Sharp.sharp
  exact ⟨r,s,h,g,t,c,0,d⟩
""")
    print('def sizes : List ℕ := '+str(list(SIZES)))
    print('\ntheorem all_attained {n : ℕ} (hn : n ∈ sizes) : Realized n := by')
    print('  simp only [sizes,List.mem_cons,List.not_mem_nil,or_false] at hn')
    print('  rcases hn with '+'|'.join(['rfl']*len(SIZES)))
    for n in SIZES:
        print('  · exact example'+str(n))
    print('\nend PlaneSix.Examples')


if __name__=='__main__':
    main()
