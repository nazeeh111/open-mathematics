import Modular

/-! Linking the length-nine columns to the length-three totals. -/
namespace Legendre
open Finset

theorem project_chain {G D F : Type} [AddCommGroup G] [AddCommGroup D] [AddCommGroup F]
    [Fintype G] [Fintype D] [DecidableEq D] [DecidableEq F]
    (π : G →+ D) (ρ : D →+ F) (x : G → ℤ) (s : F) :
    project ρ (project π x) s = project (ρ.comp π) x s :=
  calc
    _ = ∑ t, ∑ i, if π i = t then (if ρ t = s then x i else 0) else 0 :=
      sum_congr rfl fun t _ => by by_cases ht : ρ t = s <;> simp [project, ht]
    _ = _ := sum_comm.trans (by simp [project])

namespace Nine

abbrev π := cut9.toAddMonoidHom
def ρ : ZMod 9 →+ ZMod 3 :=
  (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom

theorem onto : Function.Surjective π := fun v =>
  ⟨(v.val : ZMod 333), by simp [π, cut9]⟩

theorem pair {a b : ZMod 333 → ℤ} (h : IsPair a b) (s : ZMod 9) :
    corr (project π a) s + corr (project π b) s = (if s = 0 then 668 else 0) - 74 :=
  compression h π 37 (fibers π onto 37 (by simp [ZMod.card])) s

theorem link (x : ZMod 333 → ℤ) :
    project ρ (project π x) = project modThree (project p111 x) := by
  have eq : ρ.comp π = modThree.comp p111 := by
    apply AddMonoidHom.ext
    intro i
    rw [← ZMod.natCast_zmod_val i]
    change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (cut9 (i.val : ZMod 333)) =
      ZMod.castHom (by decide : 3 ∣ 111) (ZMod 3) (cut111 (i.val : ZMod 333))
    simp only [map_natCast]
  funext i
  rw [project_chain, project_chain, eq]

theorem sum9 (q : ZMod 9 → ℤ) : (∑ i, q i) =
    q 0+q 1+q 2+q 3+q 4+q 5+q 6+q 7+q 8 := by
  rw [show (univ : Finset (ZMod 9)) = {0,1,2,3,4,5,6,7,8} by decide]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

theorem column0 (x : ZMod 9 → ℤ) : project ρ x 0 = x 0+x 3+x 6 := by
  rw [project, sum9]
  simp only [show ρ 0 = 0 by decide,
             show ρ 1 ≠ 0 by decide,
             show ρ 2 ≠ 0 by decide,
             show ρ 3 = 0 by decide,
             show ρ 4 ≠ 0 by decide,
             show ρ 5 ≠ 0 by decide,
             show ρ 6 = 0 by decide,
             show ρ 7 ≠ 0 by decide,
             show ρ 8 ≠ 0 by decide, if_true, if_false, zero_add, add_zero]

theorem column1 (x : ZMod 9 → ℤ) : project ρ x 1 = x 1+x 4+x 7 := by
  rw [project, sum9]
  simp only [show ρ 0 ≠ 1 by decide,
             show ρ 1 = 1 by decide,
             show ρ 2 ≠ 1 by decide,
             show ρ 3 ≠ 1 by decide,
             show ρ 4 = 1 by decide,
             show ρ 5 ≠ 1 by decide,
             show ρ 6 ≠ 1 by decide,
             show ρ 7 = 1 by decide,
             show ρ 8 ≠ 1 by decide, if_true, if_false, zero_add, add_zero]

theorem column2 (x : ZMod 9 → ℤ) : project ρ x 2 = x 2+x 5+x 8 := by
  rw [project, sum9]
  simp only [show ρ 0 ≠ 2 by decide,
             show ρ 1 ≠ 2 by decide,
             show ρ 2 = 2 by decide,
             show ρ 3 ≠ 2 by decide,
             show ρ 4 ≠ 2 by decide,
             show ρ 5 = 2 by decide,
             show ρ 6 ≠ 2 by decide,
             show ρ 7 ≠ 2 by decide,
             show ρ 8 = 2 by decide, if_true, if_false, zero_add, add_zero]


theorem repeated {x : ZMod 9 → ℤ} (u : ZMod 9) (h : u = 4 ∨ u = 7)
    (f : Fixed x u) : project ρ x 1 % 3 = 0 ∧ project ρ x 2 % 3 = 0 := by
  have inv : Fixed x 4 := by
    rcases h with rfl|rfl
    · exact f
    · intro i
      rw [show (4:ZMod 9)=7*7 by decide, mul_assoc, f _, f _]
  have x14 : x 4 = x 1 := by simpa using inv 1
  have x47 : x 7 = x 4 := (congrArg x (show (7:ZMod 9)=4*4 by decide)).trans (inv 4)
  have x28 : x 8 = x 2 := (congrArg x (show (8:ZMod 9)=4*2 by decide)).trans (inv 2)
  have x85 : x 5 = x 8 := (congrArg x (show (5:ZMod 9)=4*8 by decide)).trans (inv 8)
  rw [column1, column2, x47, x14, x85, x28]
  omega

end Nine
end Legendre
