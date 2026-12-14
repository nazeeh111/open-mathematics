import PinFamily
import CutMinimum

/-! For every family with disjoint ordered switches, each setting
has the same number of mountains in each longitudinal row. -/
namespace ThreeRows.Bounded.Tableau
open Bits Columns

private theorem add_last (l : List Nat) (t : Nat) : (l ++ [t]).sum = l.sum + t := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

private theorem sum_range (f : Nat → Nat) (n : Nat) :
    ((List.finRange n).map fun i => f i.val).sum = sums f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.map_cons,List.map_nil,add_last]
    exact congrArg (· + f n) ih

private theorem gap {f g : Nat → Nat} {a b : Nat} (ab : a ≤ b)
    (eq : ∀ k, a ≤ k → k < b → f k = g k) :
    sums f b + sums g a = sums g b + sums f a := by
  induction ab with
  | refl => omega
  | @step b ha ih =>
    have q := ih (fun k e h => eq k e (by omega))
    simp only [sums,eq b ha (by omega)]
    omega

variable {n d : Nat} {a b : Fin n → Nat} {g : Word → MapFolding.Assignment d}

private theorem paired_sums {f g : Nat → Nat}
    (places : ∀ i, a i < b i) (order : ∀ i j, i.val < j.val → b i < a j)
    (other : ∀ k, k < d → (∀ i, k ≠ a i ∧ k ≠ b i) → f k = g k)
    (pair : ∀ i, f (a i) + f (b i) = g (a i) + g (b i))
    (u : Nat) (bound : u ≤ d) (outside : ∀ i, u ≤ a i ∨ b i < u) :
    sums f u = sums g u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    cases u with
    | zero => rfl
    | succ k =>
      by_cases e : ∃ i, b i = k
      · obtain ⟨i,rfl⟩ := e
        have h := places i
        have l : ∀ j, a i ≤ a j ∨ b j < a i := by
          intro j
          rcases Nat.lt_trichotomy i.val j.val with p|p|p
          · exact .inl (by have := order _ _ p; omega)
          · rw [Fin.ext p]; omega
          · exact .inr (order _ _ p)
        have pre := ih (a i) (by omega) (by omega) l
        have mid : ∀ k, a i + 1 ≤ k → k < b i → f k = g k := by
          intro k hk lt
          apply other k (by omega)
          intro j
          have z := places j
          rcases Nat.lt_trichotomy i.val j.val with p|p|p
          · have := order _ _ p; omega
          · rw [Fin.ext p] at hk lt; omega
          · have := order _ _ p; omega
        have span := gap h mid
        simp only [sums] at span
        simp only [sums]
        have := pair i
        omega
      · have ex (i : Fin n) : b i ≠ k := fun eq => e ⟨i,eq⟩
        have eq := other k (by omega) (fun i => by
          have := ex i
          have := places i
          have := outside i
          omega)
        have h := ih k (by omega) (by omega) (fun i => by
          have := outside i
          have := ex i
          omega)
        simp only [sums,h,eq]

def mountains (m : MapFolding.Assignment d) (r : Fin 3) :=
  ((List.finRange (d-1)).map fun c => (m.verticalMountain (r,c)).toNat).sum

def valueAt (m : MapFolding.Assignment d) (r : Fin 3) (k : Nat) :=
  if h : k < d-1 then (m.verticalMountain (r,⟨k,h⟩)).toNat else 0

private theorem total (m : MapFolding.Assignment d) (r : Fin 3) :
    mountains m r = sums (valueAt m r) (d-1) := by
  rw [mountains,← sum_range]
  congr 1
  apply List.map_congr_left
  intro c _
  simp [valueAt,c.isLt]

theorem Pairs.preserved (h : Pairs n d g a b) {w z : Word}
    (hw : w.size = n) (hz : z.size = n) (r : Fin 3) :
    mountains (g w) r = mountains (g z) r := by
  rw [total,total]
  refine paired_sums (a := a) (b := b) (d := d-1) (fun i => (h.places i).1)
    h.order ?_ ?_ _ (Nat.le_refl _) (fun i => .inr (h.places i).2.1)
  · intro k hk ex
    have eq : (g w).verticalMountain (r,⟨k,hk⟩) = (g z).verticalMountain (r,⟨k,hk⟩) := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨i,_,e⟩ := (h.support w z hw hz r ⟨k,hk⟩).mp ne
      exact e.elim (ex i).1 (ex i).2
    simp only [valueAt,dif_pos hk,eq]
  · intro i
    have ha := Nat.lt_trans (h.places i).1 (h.places i).2.1
    have hb := (h.places i).2.1
    simp only [valueAt,dif_pos ha,dif_pos hb,(h.signs w hw i r).1,
      (h.signs w hw i r).2,(h.signs z hz i r).1,(h.signs z hz i r).2]
    cases w[i.val]?.getD false <;> cases z[i.val]?.getD false <;> decide

end ThreeRows.Bounded.Tableau
