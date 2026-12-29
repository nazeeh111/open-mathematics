import FifteenCuts

/-! A guillotine tree may use arbitrary real dimensions at every cut.
Tighten the two children independently and take a maximum in the
common direction. This removes the need for fractional cuts. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Progression

inductive RealCuts (a b : ℕ) : ℝ → ℝ → ℕ → ℕ → Prop where
  | empty {W H : ℝ} : 0≤W → 0≤H → RealCuts a b W H 0 0
  | hor : RealCuts a b b a 1 0
  | ver : RealCuts a b a b 0 1
  | beside {W H U k l K L} :
      RealCuts a b W H k l → RealCuts a b U H K L → RealCuts a b (W+U) H (k+K) (l+L)
  | above {W H V k l K L} :
      RealCuts a b W H k l → RealCuts a b W V K L → RealCuts a b W (H+V) (k+K) (l+L)

def Guillotine (W H a b k l : ℕ) := RealCuts a b W H k l

variable {X Y : ℝ} {W H a b k l : ℕ}

theorem Cuts.real (p : Cuts a b W H k l) : RealCuts a b W H k l := by
  induction p with
  | empty W H => exact .empty (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | hor => exact .hor
  | ver => exact .ver
  | beside _ _ x y => rw [Nat.cast_add]; exact x.beside y
  | above _ _ x y => rw [Nat.cast_add]; exact x.above y

theorem RealCuts.tight (p : RealCuts a b X Y k l) :
    ∃ W H : ℕ, Cuts a b W H k l ∧ (W:ℝ)≤X ∧ (H:ℝ)≤Y := by
  induction p with
  | empty hw hh => exact ⟨0,0,.empty 0 0,by simpa using hw,by simpa using hh⟩
  | hor => exact ⟨b,a,.hor,le_rfl,le_rfl⟩
  | ver => exact ⟨a,b,.ver,le_rfl,le_rfl⟩
  | beside _ _ x y =>
    obtain ⟨W,H,f,u,v⟩ := x
    obtain ⟨U,V,g,r,s⟩ := y
    refine ⟨W+U,max H V,(f.pad le_rfl (le_max_left _ _)).beside
      (g.pad le_rfl (le_max_right _ _)),?_,?_⟩
    · rw [Nat.cast_add]; exact add_le_add u r
    · rcases le_total H V with le|le
      · rwa [max_eq_right le]
      · rwa [max_eq_left le]
  | above _ _ x y =>
    obtain ⟨W,H,f,u,v⟩ := x
    obtain ⟨U,V,g,r,s⟩ := y
    refine ⟨max W U,H+V,(f.pad (le_max_left _ _) le_rfl).above
      (g.pad (le_max_right _ _) le_rfl),?_,?_⟩
    · rcases le_total W U with le|le
      · rwa [max_eq_right le]
      · rwa [max_eq_left le]
    · rw [Nat.cast_add]; exact add_le_add v s

theorem guillotine_iff : Guillotine W H a b k l ↔ Cuts a b W H k l := by
  refine ⟨fun g => ?_,Cuts.real⟩
  obtain ⟨X,Y,f,h,w⟩ := RealCuts.tight g
  exact f.pad (by exact_mod_cast h) (by exact_mod_cast w)

theorem guillotine_grid : Guillotine W H a b k l ↔ ∃ c, GridPlan a b W H c k l :=
  guillotine_iff.trans ⟨Cuts.grid,fun ⟨_,p⟩ => Cuts.of_grid p⟩

theorem Guillotine.sound (g : Guillotine W H a b k l) : RealSplit W H a b k l :=
  (guillotine_iff.mp g).sound

#print axioms RealCuts.tight
#print axioms guillotine_iff
#print axioms guillotine_grid
#print axioms Guillotine.sound
end PalletLoading.Support.Sampling.Profile.Fifteen
