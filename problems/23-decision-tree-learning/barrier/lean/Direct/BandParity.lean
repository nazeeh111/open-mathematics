import Direct.BandCompile

/-! Parity prediction from a top coefficient, with every assignment outside the free cube fixed arbitrarily. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] {S U X : Finset I} {i : I}
  {f : Map I ℚ} {r : ℕ} {T : UniformBarrier.Tree I}

def signVal (f : Map I ℚ) (Y : Finset I) := 2*f Y - 1

def gap (U X : Finset I) (f : Map I ℚ) (T : UniformBarrier.Tree I) : ℚ :=
  ∑ Y ∈ U.powerset, signVal f (Y ∪ X) * signVal (observe ℚ T) (Y ∪ X)

def Contains (U : Finset I) (f : Map I ℚ) := ∀ S : Finset I, cf f S ≠ 0 → S ⊆ U

def Accurate (r : ℕ) (f : Map I ℚ) (T : UniformBarrier.Tree I) :=
  ∀ U X, Contains U f → Disjoint U X →
    2 * (2 : ℚ)^U.card ≤ 2^r * gap U X f T

theorem Contains.after (u : Contains U f) (i : I) (b : Bool) :
    Contains (U.erase i) (pin f i b) := by
  intro Y h
  have out : i ∉ Y := fun z => h (pin_in b z)
  suffices sub : Y ⊆ U from fun j hj =>
    mem_erase.mpr ⟨fun e => out (e ▸ hj), sub hj⟩
  cases b
  · rw [pin_out out] at h
    exact u _ h
  by_cases z : cf f Y = 0
  · have e := link f out
    rw [z,sub_zero] at e
    exact (subset_insert _ _).trans (u _ (e.symm ▸ h))
  exact u _ z

theorem signs (T : UniformBarrier.Tree I) (Y : Finset I) :
    signVal (observe ℚ T) Y * signVal (observe ℚ T) Y = 1 := by
  cases h : T.run (point Y) <;> norm_num [signVal,observe,h]

omit [DecidableEq I] in
theorem signed_cf (S : Finset I) (pos : S.Nonempty) :
    cf (signVal f) S = 2 * cf f S := by
  have c : cf (fun _ : Finset I => (1:ℚ)) S = 0 :=
    constant_below _ (k := 1) (by decide) _ (card_pos.mpr pos)
  apply Eq.trans _ (sub_zero (2 * cf f S))
  rw [← c]
  unfold cf
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro y _
  unfold signVal
  ring

theorem shifted (b : Below (S.card+1) f) (h : Disjoint S X) :
    cf (fun Y => f (Y ∪ X)) S = cf f S := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j X hj ih =>
    have jn : j ∉ S := fun a => disjoint_left.mp h a (mem_insert_self _ _)
    have d : Disjoint S X := Disjoint.mono_right (subset_insert _ _) h
    have e : (fun Y => f (Y ∪ insert j X)) =
        fun Y => pin f j true (Y ∪ X) := by funext Y; simp [pin,setBit]
    rw [e,ih (b.condition j true) d]
    have eq := link f jn
    rw [b _ (by rw [card_insert_of_not_mem jn])] at eq
    exact sub_eq_zero.mp eq.symm

def Parity (S : Finset I) (z : ℚ) (T : UniformBarrier.Tree I) : Prop :=
  ∀ Y : Finset I, signVal (observe ℚ T) Y =
    z * (-1:ℚ)^(S.card - (S ∩ Y).card)

theorem parity (S : Finset I) (z : ℚ) (hz : z = -1 ∨ z = 1) :
    ∃ T : UniformBarrier.Tree I, Parity S z T ∧ height T ≤ S.card := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    rcases hz with rfl|rfl
    · exact ⟨.leaf false,by simp [Parity,signVal,observe,UniformBarrier.Tree.run],by simp [height]⟩
    exact ⟨.leaf true,by norm_num [Parity,signVal,observe,UniformBarrier.Tree.run],by simp [height]⟩
  | @insert j S hj ih =>
    obtain ⟨L,l,lh⟩ := ih (-z) (by rcases hz with rfl|rfl <;> norm_num)
    obtain ⟨R,u,rh⟩ := ih z hz
    refine ⟨.ask j L R,?_,by rw [height,card_insert_of_not_mem hj]; omega⟩
    intro Y
    rw [card_insert_of_not_mem hj]
    by_cases a : j ∈ Y
    · have d : j ∉ S ∩ Y := fun w => hj (mem_inter.mp w).1
      have e : (insert j S) ∩ Y = insert j (S ∩ Y) := by
        ext x; by_cases p : x = j <;> simp [p,a]
      rw [e,card_insert_of_not_mem d,Nat.add_sub_add_right]
      simpa [signVal,observe,UniformBarrier.Tree.run,point,a] using u Y
    have e : (insert j S) ∩ Y = S ∩ Y := by
      ext x; by_cases p : x = j <;> simp [p,a]
    have cc := card_le_card (inter_subset_left (s₁ := S) (s₂ := Y))
    rw [e,show S.card+1-(S ∩ Y).card = S.card-(S ∩ Y).card+1 by omega,pow_succ]
    have side : signVal (observe ℚ (.ask j L R)) Y = signVal (observe ℚ L) Y := by
      simp [signVal,observe,UniformBarrier.Tree.run,point,a]
    rw [side,l]
    ring

theorem parity_base (s : S.Nonempty) (b : Below (S.card+1) f) (h : Disjoint S X)
    {z : ℚ} (e : Parity S z T) :
    gap S X f T = z * (2*cf f S) := by
  rw [← shifted (X := X) b h,← signed_cf S s]
  unfold gap cf
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro Y hy
  have eq : S ∩ (Y ∪ X) = Y := by
    ext j
    rw [mem_inter,mem_union]
    exact ⟨fun t => t.2.resolve_right (disjoint_left.mp h t.1),
      fun t => ⟨mem_powerset.mp hy t,Or.inl t⟩⟩
  rw [e,eq]
  unfold signVal
  ring

end Direct.Band
