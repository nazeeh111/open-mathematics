import Direct.RuleStep

/-! A singleton forcing the desired sign costs one degree. In its
absence use a second step and then change the base. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

theorem refine_ratio {k : ℕ} {u v : ℝ} (kp : 0 < k)
    (up : 0 < u) (vp : 0 ≤ v) (le : (k:ℝ) ≤ u) :
    ceilingBase k v ≤ u+v ∧ (ceilingBase k v/(u+v))^2 ≤ (k:ℝ)/u := by
  have hv : 0 < u+v := add_pos_of_pos_of_nonneg up vp
  have lo := (base_pos kp vp).le
  have h := (min_le_right (2*(k:ℝ)) ((k:ℝ)+v))
  have cheap : ceilingBase k v ≤ (k:ℝ)+v := h
  refine ⟨cheap.trans (by linarith),?_⟩
  rw [div_pow,div_le_div_iff₀ (pow_pos hv _) up]
  by_cases g : v^2 ≤ (k:ℝ)*u
  · have sq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lo cheap 2) up.le
    linarith only [sq,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr g)]
  have left : ceilingBase k v ≤ 2*(k:ℝ) := min_le_left _ _
  have sq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lo left 2) up.le
  have bridge : 4*(k:ℝ)*u ≤ (u+v)^2 := by
    by_cases sm : u ≤ v
    · linarith only [mul_le_mul_of_nonneg_right le up.le,
        pow_le_pow_left₀ (by linarith : 0 ≤ 2*u) (by linarith : 2*u ≤ u+v) 2]
    linarith only [lt_of_not_ge g,
      pow_le_pow_left₀ (by linarith : 0 ≤ 2*v) (by linarith : 2*v ≤ u+v) 2]
  linarith only [sq,mul_le_mul_of_nonneg_left bridge (Nat.cast_nonneg k)]

theorem Serve.either {I : Type} {D : Finset I} {p r s : Test I} {q c d : ℝ} {l h : ℕ}
    (left : Serve D l h q c p) (right : Serve D l h q d r)
    (cover : ∀ P x, s P x → p P x ∨ r P x) : Serve D l h q (c+d) s := by
  apply Supply.relax (Supply.add left right) le_rfl
  intro P x
  dsimp only [mark]
  have g := cover P x
  split_ifs <;> norm_num
  tauto

variable {I : Type} [DecidableEq I] {f : Fn I} {D P : Finset I} {x : Input I}
  {i : I} {b : Bool} {u v : ℝ} {k h : ℕ}

theorem has_bit (zero : ZeroAt f i b) (data : Uses D f) (seen : ∃ y, f y = true) : i ∈ D := by
  obtain ⟨y,h⟩ := seen
  let z : Input I := fun j => if j = i then b else y j
  have t : f z = false := zero _ (if_pos rfl)
  by_contra out
  have e : Agrees D y z := by
    intro j hj
    have n : j ≠ i := by rintro rfl; contradiction
    exact (if_neg n).symm
  exact Bool.noConfusion (h.symm.trans ((data _ _ e).trans t))

theorem alternatives (zero : ZeroAt f i b) (all : demand f false P x) :
    agrees P x {i} (fun _ => b) ∨ demand (diff f i) false P x := by
  by_cases mem : i ∈ P
  · by_cases bit : x i = b
    · left
      refine ⟨singleton_subset_iff.mpr mem,?_⟩
      intro j hj
      rw [mem_singleton.mp hj]
      exact bit
    right
    intro y h
    refine (zero.pair _).mpr ⟨all _ h,zero _ ?_⟩
    have ne : y i ≠ b := (h i mem).symm ▸ bit
    simpa only [turn,if_true] using
      (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) (y i) b ne
  right
  intro y h
  refine (zero.pair _).mpr ⟨all _ h,all _ ?_⟩
  intro j hj
  have ne : j ≠ i := by rintro rfl; contradiction
  exact (if_neg ne).trans (h j hj)

variable [Fintype I]

theorem no_singletons (prior : Stage I v h) (up : 0 < u) (vp : 0 ≤ v)
    (hh : 1 ≤ h) (data : Uses D f) (low : Low k f) (nf : ¬Flat f)
    (small : (k:ℝ) ≤ u) (no : ¬∃ i b, ZeroAt f i b) :
    Serve D 1 (h+1) (u+v) ((k:ℝ)/u) (demand f false) := by
  have kp : 0 < k := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at low
    exact nf low
  obtain ⟨le,bound⟩ := refine_ratio kp up vp small
  have core := double_step (a := k) (q := ceilingBase k v) (h := h)
    (fun data low nf => cheap_rule prior hh data low nf) (base_pos kp vp) data low nf no
  have wide := (core.discount (base_pos kp vp) le).widen (Subset.refl _) (by decide : 1 ≤ 2) le_rfl
  rw [mul_one] at wide
  exact wide.relax bound fun _ _ t => t

theorem one_side (prior : Stage I v h) (up : 0 < u) (vp : 0 ≤ v)
    (hh : 1 ≤ h) (data : Uses D f) (low : Low k f) (seen : ∃ y, f y = true)
    (small : (k:ℝ) ≤ u) :
    Serve D 1 (h+1) (u+v) ((k:ℝ)/u) (demand f false) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨y,yes⟩ := seen
    apply Serve.zero (by simp)
    intro P x h
    exact Bool.noConfusion (yes.symm.trans ((low y x).trans (h x (fun _ _ => rfl))))
  | succ k recK =>
    by_cases literal : ∃ i b, ZeroAt f i b
    · obtain ⟨i,b,z⟩ := literal
      have next := recK (data.flip i) (low i) (z.hit seen)
        (le_trans (by exact_mod_cast Nat.le_succ k) small)
      have mem := has_bit z data seen
      have now := Serve.atom (l := 1) (h := h+1) (q := u+v)
        (T := {i}) (D := D) ⟨singleton_subset_iff.mpr mem,by simp,by simp⟩ (fun _ => b)
      apply (now.either next (s := demand f false) (fun _ _ hp => alternatives z hp)).relax _
        (fun _ _ t => t)
      rw [weightP,card_singleton,pow_one,Nat.cast_succ,add_div]
      linarith only [one_div_le_one_div_of_le up (le_add_of_nonneg_right vp)]
    by_cases nf : Flat f
    · obtain ⟨y,yes⟩ := seen
      apply Serve.zero (div_nonneg (Nat.cast_nonneg _) up.le)
      intro P x h
      exact Bool.noConfusion (yes.symm.trans ((nf y x).trans (h x (fun _ _ => rfl))))
    exact no_singletons prior up vp hh data low nf small literal

theorem signed_rule (prior : Stage I v h) (up : 0 < u) (vp : 0 ≤ v)
    (hh : 1 ≤ h) (data : Uses D f) (low : Low k f) (seen : ∃ y, f y ≠ b)
    (small : (k:ℝ) ≤ u) :
    Serve D 1 (h+1) (u+v) ((k:ℝ)/u) (demand f b) := by
  let g := fun y => f y ^^ b
  have uses : Uses D g := fun x y e => by simp only [g,data x y e]
  have bound : Low k g := low_xor low (constant k b)
  obtain ⟨z,ne⟩ := seen
  have truth : g z = true :=
    (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ ne
  apply (one_side prior up vp hh uses bound ⟨z,truth⟩ small).relax le_rfl
  intro P x hp y e
  simp [g,hp y e]

end Direct.Primes.Flow
