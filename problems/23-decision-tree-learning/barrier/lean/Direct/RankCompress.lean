import Direct.RankShrink

/-! A logarithmic number of non-heavy samples suffices. The input
subspace and the admitted lists may depend on the full random table. -/

open Finset Direct.Coding Direct.Windows
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity
variable {m N J h g d T : ℕ} {E : Hom m N} {z : Family N J h g}
  {B : Finset (Fin (2*g))}

theorem stages (good : ¬failure E z) (few : B.card ≤ g) (L : Lists h g)
    (limit : ∀ i ∉ B, (L i).card ≤ T) (V : Hom d m)
    (inj : Function.Injective V) (cap : d ≤ J) (r : ℕ) :
    ∃ (S : Finset (Fin (2*g))) (e : ℕ) (U : Hom e m),
      S.card ≤ r ∧ (∀ i ∈ S, i ∉ B) ∧
      (e ≤ 4*T ∨ e*4^r ≤ d*3^r) ∧
      ∀ x ∈ LinearMap.range V, (∀ i ∈ S, admits E z L i x) → x ∈ LinearMap.range U := by
  induction r generalizing d with
  | zero => exact ⟨∅,d,V,by simp,by simp,Or.inr (by simp),fun _ h _ => h⟩
  | succ r ih =>
    by_cases small : d ≤ 4*T
    · exact ⟨∅,d,V,by simp,by simp,Or.inl small,fun _ h _ => h⟩
    obtain ⟨i,t,W,out,decr,iw,step⟩ := shrink good few L limit V inj (by omega) cap
    obtain ⟨S,e,U,sz,light,progress,keep⟩ := ih W iw (by omega)
    refine ⟨insert i S,e,U,(card_insert_le _ _).trans (Nat.succ_le_succ sz),?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact out
      exact light j h
    · refine progress.imp_right (fun le => ?_)
      calc
        e*4^(r+1) = 4*(e*4^r) := by rw [pow_succ]; ac_rfl
        _ ≤ 4*(t*3^r) := Nat.mul_le_mul_left 4 le
        _ = 4*t*3^r := by rw [mul_assoc]
        _ ≤ 3*d*3^r := Nat.mul_le_mul_right _ decr
        _ = _ := by rw [pow_succ]; ac_rfl
    intro x hx all
    exact keep _ (step x hx (all i (mem_insert_self _ _))) (fun _ b => all _ (mem_insert_of_mem b))

def rounds (J : ℕ) := 3*(Nat.log 2 J + 1)

theorem enough (cap : d ≤ J) : d*3^rounds J < 4^rounds J := by
  let r := Nat.log 2 J + 1
  have b : d < 2^r := lt_of_le_of_lt cap (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  calc
    _ < 2^r*3^rounds J := Nat.mul_lt_mul_of_pos_right b (by positivity)
    _ = (2*3^3)^r := by rw [mul_pow,← pow_mul]; rfl
    _ ≤ (4^3)^r := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul]; rfl

def survivors (V : Hom d m) (E : Hom m N) (z : Family N J h g) (L : Lists h g)
    (S : Finset (Fin (2*g))) :=
  univ.filter fun x => x ∈ LinearMap.range V ∧ ∀ i ∈ S, admits E z L i x

theorem compress (good : ¬failure E z) (few : B.card ≤ g) (L : Lists h g)
    (limit : ∀ i ∉ B, (L i).card ≤ T)
    (V : Hom d m) (inj : Function.Injective V) (cap : d ≤ J) :
    ∃ S : Finset (Fin (2*g)), S.card ≤ rounds J ∧ (∀ i ∈ S, i ∉ B) ∧
      (survivors V E z L S).card ≤ 2^(4*T) := by
  obtain ⟨S,e,U,size,light,progress,keep⟩ := stages good few L limit V inj cap (rounds J)
  have bound : e ≤ 4*T := by
    rcases progress with hit|slow
    · exact hit
    have h := enough cap
    by_contra! high
    have bad : 4^rounds J ≤ e*4^rounds J := by
      simpa only [one_mul] using Nat.mul_le_mul_right (4^rounds J) (by omega : 1 ≤ e)
    exact (not_lt_of_ge (bad.trans slow)) h
  refine ⟨S,size,light,?_⟩
  have sub : survivors V E z L S ⊆ univ.image U := by
    intro x hx
    obtain ⟨_,hv,yes⟩ := mem_filter.mp hx
    obtain ⟨u,hu⟩ := keep x hv yes
    exact mem_image.mpr ⟨u,mem_univ _,hu⟩
  apply ((card_le_card sub).trans card_image_le).trans
  rw [card_univ,words_card]
  exact Nat.pow_le_pow_right (by decide) bound

end Direct.Parity
