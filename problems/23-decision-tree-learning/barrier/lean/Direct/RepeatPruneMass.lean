import Direct.RepeatPruneCube

/-!
# Original path masses and the retained face

Writing the pins of a face samples that face uniformly. This connects
the two conditional influences to counts of actual changing edges. A
deleted pin can only increase the joint mass. Total influence uses the
integer bound on the number of distinct tests in the target tree.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Prune
open Cut Pivot

variable {I : Type} [DecidableEq I] [Fintype I] {A F : Face I} {i : I}

def pins (F : Face I) : Finset I := univ.filter fun i => F i ≠ none

def width (F : Face I) := (pins F).card

omit [DecidableEq I] in
theorem width_blank : width (blank : Face I) = 0 := by simp [width,pins,blank]

theorem width_pin (free : F i = none) (b : Bool) :
    width (pin F i b) = width F + 1 := by
  have e : pins (pin F i b) = insert i (pins F) := by
    ext j
    by_cases h : j = i <;> simp [pins,pin,h]
  rw [width,e,card_insert_of_not_mem (by simp [pins,free])]
  rfl

omit [DecidableEq I] in
theorem Under.width_le (u : Under F A) : width F ≤ width A := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hj).2 (u.free h)⟩

/-- Integral over a face with the mass of the full cube as denominator. -/
def restrictedAvg (F : Face I) (h : Input I → ℚ) :=
  avg fun x => if Fits F x then h x else 0

theorem avg_endpoint (h : Input I → ℚ) (i : I) (b : Bool) :
    avg (fun x => h (endpoint i b x)) =
      2 * avg (fun x => if x i = b then h x else 0) := by
  have eq := avg_split (fun x => if x i = b then h x else 0) i
  cases b <;> simpa [avg,endpoint] using eq

theorem avg_write (F : Face I) (h : Input I → ℚ) :
    avg (fun x => h (write F x)) = (2 : ℚ)^width F * restrictedAvg F h := by
  induction e : width F generalizing F h with
  | zero =>
    have empty : F = blank := by
      funext j
      change F j = none
      by_contra some
      have pos : 0 < width F := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,some⟩⟩
      omega
    subst F
    simp [restrictedAvg,Fits,blank,write_blank]
  | succ n ih =>
    have pos : 0 < width F := by omega
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨b,hb⟩ : ∃ b, F j = some b := by
      cases eq : F j with
      | none => exact ((mem_filter.mp hj).2 eq).elim
      | some b => exact ⟨b,rfl⟩
    let G := Function.update F j none
    have free : G j = none := by simp [G]
    have back : pin G j b = F := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [pin,hb]
      simp [pin,G,hk]
    have w : width G = n := by
      rw [← back,width_pin free] at e
      exact Nat.succ.inj e
    have step := ih G (fun y => if y j = b then h y else 0) w
    have val (x : Input I) : write G x j = x j := by simp [write,free]
    simp only [val] at step
    have mask : restrictedAvg G (fun y => if y j = b then h y else 0) =
        restrictedAvg (pin G j b) h := by
      simp only [restrictedAvg,fits_pin free,ite_and]
    rw [mask] at step
    have eq := avg_endpoint (fun x => h (write G x)) j b
    rw [step] at eq
    rw [← back]
    simp only [write_pin free]
    rw [eq,pow_succ]
    ring

def joint (f : Input I → Bool) (F : Face I) (i : I) : ℚ :=
  ((cube F ∩ pivots f i).card : ℚ) / Fintype.card (Input I)

theorem joint_nonneg (f : Input I → Bool) (F : Face I) (i : I) : 0 ≤ joint f F i :=
  div_nonneg (Nat.cast_nonneg _) (volume_pos I).le

theorem joint_blank (f : Input I → Bool) (i : I) :
    joint f blank i = ((pivots f i).card : ℚ) / Fintype.card (Input I) := by
  have all : cube (blank : Face I) = univ := by ext; simp [cube,blank,Fits]
  simp only [joint,all,univ_inter]

theorem joint_mono (f : Input I → Bool) (u : Under F A) (i : I) :
    joint f A i ≤ joint f F i := by
  apply div_le_div_of_nonneg_right _ (volume_pos I).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨h,p⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u.fits (mem_filter.mp h).2⟩,p⟩

theorem restricted_influence (f : Input I → Bool) (F : Face I) (i : I) :
    restrictedAvg F (fun x => disagree (f (endpoint i false x)) (f (endpoint i true x))) =
      joint f F i := by
  have eq : cube F ∩ pivots f i =
      univ.filter fun x => Fits F x ∧ f (endpoint i false x) ≠ f (endpoint i true x) := by
    ext
    simp [cube,pivots]
  rw [restrictedAvg,avg,joint,eq,← sum_boole]
  simp only [disagree,ite_and]

theorem influence_eq (f : Input I → Bool) (e : F i = none) :
    influence f F i = 2^width F * joint f F i := by
  rw [← restricted_influence]
  have eq := avg_write F
    (fun x => disagree (f (endpoint i false x)) (f (endpoint i true x)))
  simpa only [influence,dist,fixBit,rest,write_endpoint e] using eq

theorem influence_nonneg (f : Input I → Bool) (F : Face I) (i : I) :
    0 ≤ influence f F i := dist_nonneg _ _

theorem influence_le_one (f : Input I → Bool) (F : Face I) (i : I) :
    influence f F i ≤ 1 := dist_le_one _ _

theorem total_joint (t : DT I) {D : ℕ} (cap : t.leaves ≤ 2^D) :
    (∑ i, joint t.run blank i) ≤ (D : ℚ) := by
  simp only [joint_blank,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  rw [← div_eq_mul_inv,div_le_iff₀ (volume_pos I),mul_comm,← Nat.cast_mul]
  exact Nat.cast_le.mpr (total_influence t cap)

omit [Fintype I] in
theorem leaves_prune (t : DT I) (F : Face I) : (prune t F).leaves ≤ t.leaves := by
  induction t generalizing F with
  | leaf => exact le_rfl
  | ask i l r il ir =>
    rw [prune,Tree.leaves]
    cases e : F i with
    | none => exact Nat.add_le_add (il _) (ir _)
    | some b =>
      cases b
      · exact (il _).trans (Nat.le_add_right _ _)
      · exact (ir _).trans (Nat.le_add_left _ _)

omit [Fintype I] in
theorem run_prune (t : DT I) (F : Face I) : (prune t F).run = rest t.run F := by
  funext x
  induction t generalizing F with
  | leaf => rfl
  | ask i l r il ir =>
    rw [prune]
    cases e : F i with
    | none =>
      have same : write (pin F i (x i)) x = write F x := by
        funext j
        by_cases h : j = i
        · subst j
          simp [pin,write,e]
        simp [pin,write,h]
      have val : write F x i = x i := by simp [write,e]
      cases b : x i <;> rw [b] at same
      · simpa [Tree.run,rest,val,b,same] using il (pin F i false)
      · simpa [Tree.run,rest,val,b,same] using ir (pin F i true)
    | some b =>
      have val : write F x i = b := by simp [write,e]
      cases b
      · simpa [Tree.run,rest,val] using il F
      · simpa [Tree.run,rest,val] using ir F

/-- The total conditional influence on any face, including the pinned
coordinates whose contributions are zero. -/
theorem total_conditional (t : DT I) (F : Face I) {D : ℕ} (cap : t.leaves ≤ 2^D) :
    (∑ i, influence t.run F i) ≤ (D : ℚ) := by
  have eq (i : I) : influence t.run F i = joint (prune t F).run blank i := by
    rw [run_prune]
    exact influence_eq (rest t.run F) (F := blank) (i := i) rfl |>.trans
      (by rw [width_blank,pow_zero,one_mul])
  simp_rw [eq]
  exact total_joint _ ((leaves_prune t F).trans cap)

end Direct.Repetition.Prune
