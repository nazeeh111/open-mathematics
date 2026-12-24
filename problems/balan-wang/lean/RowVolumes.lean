import Projections

/-! Squared row volumes by orthogonal projection. The product is
independent of the choice of the last row. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}

def wt (a : ArrayR n m) (S : Sites n) : ℝ :=
  if h : S.Nonempty then
    wt a (S.erase h.choose) * sq (pr a (S.erase h.choose) (a h.choose))
  else 1
termination_by S.card
decreasing_by exact card_erase_lt_of_mem h.choose_spec

theorem Stable.swap_product (h : Stable a t) (hs : S.card < m) (hi : i ∉ S) (j : Fin n) :
    sq (pr a S (a i)) * sq (pr a (insert i S) (a j)) =
      sq (pr a S (a i)) * sq (pr a S (a j)) - ip (pr a S (a j)) (pr a S (a i)) ^ 2 := by
  have e := h.proj_pos hs hi
  rw [← pr_self a (insert i S),pr_insert,ip_sub,ip_smul,pr_self a S (a j),
      pr_ip _ (pr_null a S (a i)),mul_sub,← mul_assoc,
      mul_div_cancel₀ _ e.ne',pow_two]

theorem Stable.volume_erase (h : Stable a t) (hs : S.card ≤ m) (hi : i ∈ S) :
    wt a S = wt a (S.erase i) * sq (pr a (S.erase i) (a i)) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    have hn : S.Nonempty := ⟨i,hi⟩
    let j := hn.choose
    have hj : j ∈ S := hn.choose_spec
    have rec' : wt a S = wt a (S.erase j) * sq (pr a (S.erase j) (a j)) := by
      conv_lhs => rw [wt,dif_pos hn]
    rw [rec']
    by_cases eq : i = j
    · rw [eq]
    let T := (S.erase i).erase j
    have hi' : i ∈ S.erase j := mem_erase.mpr ⟨eq,hi⟩
    have hj' : j ∈ S.erase i := mem_erase.mpr ⟨Ne.symm eq,hj⟩
    have hti : i ∉ T := fun e => (not_mem_erase i S) (mem_of_mem_erase e)
    have htj : j ∉ T := not_mem_erase _ _
    have l := card_erase_lt_of_mem hi
    have lt : T.card < m := card_erase_le.trans_lt (l.trans_le hs)
    have ri := ih (S.erase j) (erase_ssubset hj) (card_erase_le.trans hs) hi'
    have rj := ih (S.erase i) (erase_ssubset hi) (card_erase_le.trans hs) hj'
    rw [erase_right_comm] at ri
    have ai : insert i T = S.erase j := by unfold T; rw [erase_right_comm,insert_erase hi']
    have aj : insert j T = S.erase i := insert_erase hj'
    have e := h.swap_product lt hti j
    have f := h.swap_product lt htj i
    rw [ai] at e
    rw [aj,ip_comm (pr a T (a i))] at f
    rw [ri,rj,mul_assoc,mul_assoc,e,f,mul_comm (sq (pr a T (a i))) _]

theorem Stable.volume_insert (h : Stable a t) (hs : S.card < m) (hi : i ∉ S) :
    wt a (insert i S) = wt a S * sq (pr a S (a i)) := by
  rw [h.volume_erase (S := insert i S) (by rw [card_insert_of_not_mem hi]; omega)
    (mem_insert_self i _),erase_insert hi]

theorem Stable.weight_pos (h : Stable a t) (hs : S.card ≤ m) : 0 < wt a S := by
  induction S using Finset.induction_on with
  | empty => simp [wt]
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi] at hs
    rw [h.volume_insert (by omega) hi]
    exact mul_pos (ih (by omega)) (h.proj_pos (by omega) hi)

def level (n k : ℕ) : Finset (Sites n) := powersetCard k univ

@[simp] theorem in_level {k : ℕ} : S ∈ level n k ↔ S.card = k := by
  simp [level,mem_powersetCard]

theorem move_down {β : Type*} [AddCommMonoid β] (k : ℕ) (f : Sites n → Fin n → β) :
    (∑ J ∈ level n (k+1), ∑ i ∈ J, f (J.erase i) i) =
      ∑ H ∈ level n k, ∑ i ∈ Hᶜ, f H i := by
  classical
  have sub (J : Sites n) (g : Fin n → β) : (∑ i ∈ J, g i) =
      ∑ i, if i ∈ J then g i else 0 := by rw [← sum_filter]; simp
  conv_lhs => enter [2,J]; rw [sub J]
  conv_rhs => enter [2,H]; rw [sub Hᶜ]
  rw [sum_comm,sum_comm (s := level n k)]
  apply sum_congr rfl
  intro i _
  simp only [mem_compl]
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun J _ => J.erase i) (fun H _ => insert i H) ?_ ?_ ?_ ?_ ?_
  · intro J hj
    obtain ⟨h0,h1⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨in_level.mpr (by rw [card_erase_of_mem h1,in_level.mp h0]; omega),
      not_mem_erase _ _⟩
  · intro H hh
    obtain ⟨h0,h1⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨in_level.mpr (by rw [card_insert_of_not_mem h1,in_level.mp h0]),
      mem_insert_self i _⟩
  · intro J hj
    exact insert_erase (mem_filter.mp hj).2
  · intro H hh
    exact erase_insert (mem_filter.mp hh).2
  · intro J _
    rfl

def mass (a : ArrayR n m) (k : ℕ) : ℝ := ∑ S ∈ level n k, wt a S

theorem Stable.mass_pos (h : Stable a t) {k : ℕ} (hk : k ≤ m) :
    0 < mass a k := by
  have hn : (level n k).Nonempty := powersetCard_nonempty.mpr
    (show k ≤ (univ : Sites n).card by simpa using hk.trans h.size)
  exact sum_pos (fun _ hs => h.weight_pos ((in_level.mp hs).trans_le hk)) hn

end CriticalFrames.Geometry
end
