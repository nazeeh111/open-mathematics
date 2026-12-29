import Direct.FairMass

/-! The cost certificate implies a lower bound against arbitrary binary
decision trees, including those which stop early or reread a bit. -/
open UniformBarrier Finset
noncomputable section
namespace Direct.UniformCost

set_option maxHeartbeats 900000
variable {I : Type} [DecidableEq I] [Fintype I]

def fits (r : Box I) (x : Input I) : Prop := ∀ i, r i = none ∨ r i = some (x i)
instance (r : Box I) (x : Input I) : Decidable (fits r x) := by
  unfold fits; infer_instance

def cube (r : Box I) : Finset (Input I) := univ.filter (fits r)
def tot (r : Box I) (F : Input I → ℚ) := ∑ x ∈ cube r, F x

theorem mem (r : Box I) (x : Input I) : x ∈ cube r ↔ fits r x := by
  simp only [cube,mem_filter,mem_univ,true_and]

theorem split_at {r : Box I} {i : I} (h : r i = none) (b : Bool) (x : Input I) :
    x ∈ cube (set r i b) ↔ x ∈ cube r ∧ x i = b := by
  rw [mem,mem]
  constructor
  · intro a
    refine ⟨?_,?_⟩
    · intro j
      by_cases e : j = i
      · exact Or.inl (by rw [e,h])
      simpa [set,Function.update_of_ne e] using a j
    · simpa [set,eq_comm] using a i
  · rintro ⟨a,e⟩ j
    by_cases eq : j = i
    · subst j; simp [set,e]
    simpa [set,Function.update_of_ne eq] using a j

theorem sum_at {r : Box I} {i : I} (h : r i = none) (F : Input I → ℚ) :
    tot r F = tot (set r i false) F + tot (set r i true) F := by
  have one : cube r = cube (set r i false) ∪ cube (set r i true) := by
    ext x; rw [mem_union,split_at h,split_at h]
    cases x i <;> simp
  have disj : Disjoint (cube (set r i false)) (cube (set r i true)) := by
    rw [disjoint_left]
    intro x hx hy
    rw [split_at h] at hx hy
    exact Bool.false_ne_true (hx.2.symm.trans hy.2)
  unfold tot
  rw [one,sum_union disj]

def toggle (x : Input I) (i : I) : Input I := Function.update x i (!(x i))

omit [Fintype I] in
theorem toggle_twice (x : Input I) (i : I) : toggle (toggle x i) i = x := by
  funext j; by_cases e : j = i <;> simp [toggle,e,Function.update_apply]

theorem toggle_mem {r : Box I} {i : I} {b : Bool} {x : Input I} (h : r i = none)
    (a : x ∈ cube (set r i b)) : toggle x i ∈ cube (set r i (!b)) := by
  rw [split_at h,mem] at a ⊢
  refine ⟨?_,by simp [toggle,a.2]⟩
  intro j
  by_cases e : j = i
  · exact Or.inl (by rw [e,h])
  simpa [toggle,Function.update_of_ne e] using a.1 j

theorem equal_halves {r : Box I} {i : I} (h : r i = none) :
    (cube (set r i false)).card = (cube (set r i true)).card := by
  refine card_bij' (fun x _ => toggle x i) (fun y _ => toggle y i)
    (fun x hx => toggle_mem h hx) (fun x hx => toggle_mem h hx)
    (fun x _ => toggle_twice x i) (fun y _ => toggle_twice y i)

theorem card_at {r : Box I} {i : I} (h : r i = none) :
    ((cube r).card : ℚ) = 2 * (cube (set r i true)).card := by
  have a := sum_at h (fun _ => 1)
  simp only [tot,sum_const,nsmul_eq_mul,mul_one,equal_halves h] at a
  linarith

theorem sum_from_child {r : Box I} {i : I} {b : Bool}
    (h : r i = none) (F G : Input I → ℚ)
    (e : ∀ x, x i = b → F x = G x) :
    tot (set r i b) F = tot (set r i b) G :=
  sum_congr rfl fun x hx => e x ((split_at h b x).mp hx).2

def remaining (r : Box I) := univ.filter fun i => r i = none

theorem progress {r : Box I} {i : I} (h : r i = none) (b : Bool) :
    (remaining (set r i b)).card < (remaining r).card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨i,?_,?_⟩
  · intro j hj
    simp only [remaining,mem_filter,mem_univ,true_and,set,Function.update_apply] at hj ⊢
    split at hj
    · contradiction
    exact hj
  · simp [remaining,h]
  simp [remaining,set]

theorem single (x : Input I) : cube (full x) = {x} := by
  ext y
  rw [mem,mem_singleton]
  unfold fits full
  constructor
  · intro h
    funext i
    simpa [eq_comm] using h i
  rintro rfl j
  exact Or.inr rfl

variable {f : Input I → Bool} {K : ℚ}

theorem observed (H : Bound f K) (r : Box I) :
    tot r (fun x => sign (f x)) = (cube r).card * H.bias r := by
  by_cases a : ∃ i, r i = none
  · obtain ⟨i,hi⟩ := a
    rw [sum_at hi,observed H (set r i false),observed H (set r i true),
        equal_halves hi,← mul_add,H.mart _ _ hi,card_at hi]
    ring
  have e : r = full (fun i => (r i).getD false) := by
    funext i
    have b : r i ≠ none := fun hn => a ⟨i,hn⟩
    simp only [full]
    cases c : r i with
    | none => contradiction
    | some v => rfl
  rw [e,H.atEnd,tot,single]
  simp
termination_by (remaining r).card
decreasing_by all_goals exact progress hi _

def reads : UniformBarrier.Tree I → Input I → ℚ
  | .leaf _, _ => 0
  | .ask i l t, x => 1 + (if x i then reads t x else reads l x)

def score (f : Input I → Bool) (K : ℚ) (T : UniformBarrier.Tree I) (x : Input I) : ℚ :=
  K * (sign (T.run x) * sign (f x)) - reads T x

theorem step_score (f : Input I → Bool) (K : ℚ) (i : I)
    (l t : UniformBarrier.Tree I) (b : Bool) (r : Box I)
    (h : ∀ x ∈ cube r, x i = b) :
    tot r (score f K (.ask i l t)) =
      tot r (score f K (if b then t else l)) - (cube r).card := by
  have a : tot r (fun _ => 1) = (cube r).card := by simp [tot]
  rw [← a]
  unfold tot
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x hx
  cases b <;> simp [score,UniformBarrier.Tree.run,reads,h x hx] <;> ring

theorem earned (H : Bound f K) (t : UniformBarrier.Tree I) (r : Box I) :
    tot r (score f K t) ≤ (cube r).card * H.pay r := by
  induction t generalizing r with
  | leaf b =>
    have e : tot r (score f K (.leaf b)) =
        K * (sign b * tot r (fun x => sign (f x))) := by
      simp [tot,score,reads,UniformBarrier.Tree.run,mul_sum]
    rw [e,observed]
    have d : sign b * H.bias r ≤ |H.bias r| := by
      cases b
      · simpa [sign] using (neg_le_abs (H.bias r))
      simpa [sign] using (le_abs_self (H.bias r))
    have a := le_trans (mul_le_mul_of_nonneg_left d H.nonneg) (H.cover r)
    have z := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℚ) (cube r).card)
    linarith only [z]
  | ask i l t il it =>
    cases hi : r i with
    | some v =>
      have e (x) (hx : x ∈ cube r) : x i = v := by
        simpa [hi,eq_comm] using ((mem r x).mp hx i)
      rw [step_score _ _ i l t v r e]
      have p := Nat.cast_nonneg (α := ℚ) (cube r).card
      cases v
      · exact le_trans (sub_le_self _ p) (il r)
      exact le_trans (sub_le_self _ p) (it r)
    | none =>
      rw [sum_at hi,
          step_score _ _ i l t false _ (fun x hx => ((split_at hi false x).mp hx).2),
          step_score _ _ i l t true _ (fun x hx => ((split_at hi true x).mp hx).2)]
      have a := il (set r i false)
      have c := it (set r i true)
      rw [equal_halves hi] at a
      rw [equal_halves hi,card_at hi]
      have p := mul_le_mul_of_nonneg_left (H.price r i hi)
        (Nat.cast_nonneg (α := ℚ) (cube (set r i true)).card)
      simp only [Bool.false_eq_true,↓reduceIte]
      linarith only [a,c,p]

theorem average_cost (H : Bound f K) (T : UniformBarrier.Tree I) :
    K * (∑ x : Input I, if T.run x = f x then (1:ℚ) else -1) ≤
      ∑ x, reads T x := by
  have a := earned H T blank
  have all : cube (blank : Box I) = univ := by ext x; simp [mem,fits,blank]
  have sg (x : Input I) :
      sign (T.run x) * sign (f x) = if T.run x = f x then (1:ℚ) else -1 := by
    cases T.run x <;> cases f x <;> norm_num [sign]
  rw [H.initial,mul_zero,tot,all] at a
  simp only [score,sg,sum_sub_distrib,← mul_sum] at a
  exact sub_nonpos.mp a

end Direct.UniformCost
