"""Generate exact Lean reductions from the two monotone scans."""
from pathlib import Path
import runpy
M = runpy.run_path(str(Path(__file__).with_name('mesh_rows.py')))
records = M['records']

print('''import Prophet58.MeshIdentity
import Prophet58.MeshCheck

/-! Nine finite integer calculations on consecutive one-choice partitions. -/
namespace Prophet58.Mesh.Check
noncomputable section

theorem read {m l r : ℕ} {xs ys : List ℕ} (h : certify m l r xs ys = true) :
    1/(1+decode r) ≤ val 1 (m+2) ∧ val 1 (m+2) ≤ 1/(1+decode l) := by
  obtain ⟨a,A⟩ := exists_boundary (show 2 ≤ m+2 by omega)
  obtain ⟨v,w⟩ := bracket A h
  rw [A.identity,← one_div]
  have ha := A.positive
  have hl := nn l
  exact ⟨one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl w),
    one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl v)⟩

theorem case1 : 1 ≤ val 1 1 := (full_val 0).ge
''')
for n in range(2, 11):
    (l, xs), (r, ys) = records(n)
    print(f'''theorem case{n} : 1/(1+decode {r}) ≤ val 1 {n} ∧ val 1 {n} ≤ 1/(1+decode {l}) := by
  apply read (m := {n-2}) (xs := {xs}) (ys := {ys})
  decide +kernel
''')
print('''theorem threshold {a : ℝ} (A : Boundary 10 a) : 2/7 ≤ a := by
  have e := case10.2
  rw [A.identity] at e
  have h : 1/(1+a) ≤ 1/(1+decode 301000) := by rwa [one_div]
  have hp := A.positive
  have u := (one_div_le_one_div (by positivity : 0 < 1+a)
    (show 0 < 1+decode 301000 by have := nn 301000; positivity)).mp h
  norm_num [decode,S] at u
  linarith only [u]

theorem early {n : ℕ} (h : 1 ≤ n) (u : n ≤ 9) :
    1/(100*(n:ℝ)^2) < val 1 n - val 1 (n+1) := by
  rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl''')
for n in range(1, 10):
    left = 'case1' if n == 1 else f'case{n}.1'
    print(f'''  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub {left} case{n+1}.2)''')
print('''
end
end Prophet58.Mesh.Check''')
