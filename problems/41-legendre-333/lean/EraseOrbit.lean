import Nine

namespace Legendre.Erase
open Finset

abbrev Place := Option (Fin 9 × Fin 4)


/-- The 9 fibers, one fixed point and nine 154-orbits per fiber. -/
def idx (x : ZMod 9 × Place) : ZMod 333 :=
  ↑(37*x.1.val + (match x.2 with
    | none => 0
    | some (i,j) => 9*2^i.val*154^j.val : ℕ))

def labels : List Place :=
  [none, some (2,2), some (3,2), some (1,3), some (4,2), some (7,0), some (2,3), some (7,3), some (5,2), some (0,0), some (8,0), some (5,3), some (3,3), some (4,1), some (8,3), some (6,1), some (6,2), some (0,1), some (1,0), some (1,2), some (0,3), some (6,0), some (6,3), some (8,1), some (4,3), some (3,1), some (5,1), some (8,2), some (0,2), some (5,0), some (7,1), some (2,1), some (7,2), some (4,0), some (1,1), some (3,0), some (2,0)]

def read (x : ZMod 333) : ZMod 9 × Place :=
  (↑x.val, labels.getD (x.val % 37) none)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem read_idx : ∀ p, read (idx p) = p := by decide

noncomputable def coords : (ZMod 9 × Place) ≃ ZMod 333 :=
  Equiv.ofBijective idx
    ((Fintype.bijective_iff_injective_and_card _).mpr
     ⟨Function.LeftInverse.injective read_idx, by simp [Place, ZMod.card]⟩)

abbrev π := cut9.toAddMonoidHom

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem proj_idx : ∀ t u, π (idx (t,u)) = t := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem orbit_idx : ∀ (t : ZMod 9) (i : Fin 9) (j : Fin 4),
    idx (t,some (i,j)) = 154^j.val * idx (t,some (i,0)) := by decide

theorem shape (x : ZMod 333 → ℤ) (h : Fixed x 154) (s : ZMod 9) :
    project π x s = x (idx (s,none)) +
      4 * ∑ i : Fin 9, x (idx (s,some (i,0))) :=
  calc
    _ = ∑ t : ZMod 9, ∑ u : Place, if t = s then x (idx (t,u)) else 0 :=
      (Equiv.sum_comp coords (fun i => if π i = s then x i else 0)).symm.trans
        ((Fintype.sum_prod_type _).trans (sum_congr rfl fun t _ => sum_congr rfl fun u _ => by
          change (if π (idx (t,u)) = s then x (idx (t,u)) else 0) = _
          rw [proj_idx]))
    _ = ∑ u : Place, x (idx (s,u)) :=
      sum_comm.trans (by simp)
    _ = _ := (Fintype.sum_option _).trans
      (congrArg (x (idx (s,none)) + ·) ((Fintype.sum_prod_type _).trans
        (calc
          _ = ∑ i : Fin 9, ∑ _ : Fin 4, x (idx (s,some (i,0))) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
              (congrArg x (orbit_idx s i j)).trans ((h.pow j.val) _)
          _ = _ := by simp [mul_sum])))



set_option maxRecDepth 10000 in
theorem center_step : ∀ i : ZMod 9,
    idx (i,none) + 111 = idx (i+3,none) := by decide
end Legendre.Erase
