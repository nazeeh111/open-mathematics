import Direct.RankBlock

/-!
The same draw is good for all dimensions and all injective parameterizations.
No subspace, cover, or output tree has to be chosen before the draw.
-/
open Finset Direct.Coding Direct.Windows
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

variable {m N J h g d : ℕ}

def lossAt (E : Hom m N) (d : ℕ) (z : Family N J h g) :=
  ∃ V : Hom d m, Function.Injective V ∧ lose (E.comp V) z

def failure (E : Hom m N) (z : Family N J h g) :=
  ∃ d : ℕ, 0 < d ∧ d ≤ J ∧ lossAt E d z

theorem fee (room : m ≤ N) (supply : 8*N ≤ h*g)
    (s : 8 ≤ h) (b : 4 ≤ g) (fit : J ≤ h) (pos : 0 < d) :
    N+J+d*m + 2*g ≤ h*d*g := by
  have nh := Nat.mul_le_mul_left h b
  have ng := Nat.mul_le_mul_right g s
  have bigger : h*g ≤ d*(h*g) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (h*g) (show 1 ≤ d from pos)
  linarith only [bigger,fit,nh,ng,Nat.mul_le_mul_left d room,supply,
    Nat.mul_le_mul_left d supply,Nat.zero_le (h*g)]

variable [NeZero N]

theorem fixed_dim {E : Hom m N} (dist : Distant E) (room : m ≤ N) (supply : 8*N ≤ h*g)
    (s : 8 ≤ h) (b : 4 ≤ g) (fit : J ≤ h) (pos : 0 < d) (cap : d ≤ J) :
    Rare (lossAt (J := J) (h := h) (g := g) E d) (N+J) := by
  letI := homFin d m
  refine Rare.any (J := Hom d m) (c := d*m)
    (fun V z => Function.Injective V ∧ lose (E.comp V) z) (fun _ h => h)
    (maps_card d m).le ?_
  intro V
  by_cases inj : Function.Injective V
  · exact (family_bound (dist.restrict V inj) pos cap fit (fee room supply s b fit pos)).weaken
      le_rfl (fun _ q => q.2)
  simp [Rare,mass,inj]

theorem uniform_rank {E : Hom m N} (dist : Distant E) (room : m ≤ N) (supply : 8*N ≤ h*g)
    (s : 8 ≤ h) (b : 4 ≤ g) (fit : J ≤ h) :
    Rare (failure (J := J) (h := h) (g := g) E) N := by
  refine Rare.any (J := Fin J) (c := J) (fun i => lossAt E (i.val+1)) ?_ ?_ ?_
  · rintro z ⟨d,pos,bound,bad⟩
    refine ⟨⟨d-1,by omega⟩,?_⟩
    dsimp
    rwa [Nat.sub_add_cancel pos]
  · rw [Fintype.card_fin]
    exact (Nat.lt_two_pow_self).le
  exact fun i => fixed_dim dist room supply s b fit (Nat.succ_pos _) i.isLt

end Direct.Parity
