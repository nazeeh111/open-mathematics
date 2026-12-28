import Monotone.Moments

/-! Independent failures give a lower bound on increasing events for
any interleaved search. The state here is an abstract local state.
Rational transition probabilities admit conditional negative inputs.
The hypotheses on p are the local Bellman inequalities. -/

namespace CubeTree.Race
open Function Interleave
variable {I X : Type} [DecidableEq I]

def mix (t u v : ℚ) := (1-t)*u + t*v

theorem combine {t a b c d : ℚ} (hl : 0 ≤ t) (hu : t ≤ 1)
    (h : a ≤ c) (k : b ≤ d) : mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left k hl)

def box (p : I → ℚ) (F : (I → Bool) → ℚ) :
    List I → (I → Bool) → ℚ
  | [], x => F x
  | j :: tail, x => mix (p j) (box p F tail (update x j false))
                               (box p F tail (update x j true))

def bounded (p : I → ℚ) := ∀ i, 0 ≤ p i ∧ p i ≤ 1

theorem same {p q : I → ℚ} (F : (I → Bool) → ℚ) (L : List I)
    (x : I → Bool) (eq : ∀ i ∈ L, p i = q i) :
    box p F L x = box q F L x := by
  induction L generalizing x with
  | nil => rfl
  | cons j tail ih =>
    have e : ∀ i ∈ tail, p i = q i := fun i hi => eq i (List.mem_cons_of_mem _ hi)
    rw [box, box, eq j (by simp), ih _ e, ih _ e]

theorem update_le {x y : I → Bool} {a b : Bool}
    (h : x ≤ y) (i : I) (k : a ≤ b) : update x i a ≤ update y i b := by
  intro j
  by_cases e : j = i
  · subst j
    simpa only [update_self] using k
  · simpa only [update_of_ne e] using h j

theorem increase {F : (I → Bool) → ℚ} (mono : Monotone F)
    {p q : I → ℚ} (hp : bounded p) (hq : bounded q)
    (le : p ≤ q) (L : List I) {x y : I → Bool} (h : x ≤ y) :
    box p F L x ≤ box q F L y := by
  induction L generalizing x y with
  | nil => exact mono h
  | cons i tail ih =>
    rw [box, box]
    apply le_trans (combine (hp i).1 (hp i).2
      (ih (update_le h i (show false ≤ false from le_rfl)))
      (ih (update_le h i (show true ≤ true from le_rfl))))
    have hxy : box q F tail (update y i false) ≤ box q F tail (update y i true) := by
      have aux (S : List I) {u v : I → Bool} (huv : u ≤ v) :
          box q F S u ≤ box q F S v := by
        induction S generalizing u v with
        | nil => exact mono huv
        | cons j t step =>
          rw [box, box]
          exact combine (hq j).1 (hq j).2 (step (update_le huv j le_rfl))
            (step (update_le huv j le_rfl))
      exact aux _ (update_le le_rfl i (by decide))
    unfold mix
    linarith only [mul_nonneg (sub_nonneg.mpr (le i)) (sub_nonneg.mpr hxy)]

theorem affine (p q : I → ℚ) (F : (I → Bool) → ℚ) (i : I)
    (eq : ∀ j, j ≠ i → p j = q j) (t : ℚ) (L : List I) (clean : L.Nodup)
    (x : I → Bool) :
    box (fun j => mix t (p j) (q j)) F L x = mix t (box p F L x) (box q F L x) := by
  induction L generalizing x with
  | nil =>
    simp only [box, mix]
    ring
  | cons j tail ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp clean
    simp only [box, ih rest]
    by_cases e : j = i
    · subst j
      have h : ∀ k ∈ tail, p k = q k :=
        fun k hk => eq k (by rintro rfl; contradiction)
      rw [same F tail (update x i false) h, same F tail (update x i true) h]
      unfold mix
      ring
    · rw [eq j e]
      unfold mix
      ring

def value (t : I → X → X → X → ℚ) (endPay : (I → X) → ℚ) :
    Protocol I X → (I → X) → ℚ
  | .done, z => endPay z
  | .step i a b l r, z =>
    mix (t i (z i) a b) (value t endPay l (update z i a))
                        (value t endPay r (update z i b))

theorem adaptive (L : List I) (clean : L.Nodup) (seed : I → Bool)
    {F : (I → Bool) → ℚ} (mono : Monotone F)
    (legal : I → X → X → X → Prop)
    (t : I → X → X → X → ℚ) (p : I → X → ℚ)
    (rates : ∀ i x, 0 ≤ p i x ∧ p i x ≤ 1)
    (bellman : ∀ i x a b, legal i x a b →
      0 ≤ t i x a b ∧ t i x a b ≤ 1 ∧ p i x ≤ mix (t i x a b) (p i a) (p i b))
    (endPay : (I → X) → ℚ)
    (finish : ∀ z, box (fun i => p i (z i)) F L seed ≤ endPay z)
    (tree : Protocol I X) (z : I → X) (ok : Allowed legal tree z) :
    box (fun i => p i (z i)) F L seed ≤ value t endPay tree z := by
  induction tree generalizing z with
  | done => exact finish z
  | step i a b l r il ir =>
    obtain ⟨step,left,right⟩ := ok
    obtain ⟨hl,hu,ineq⟩ := bellman i (z i) a b step
    let u := t i (z i) a b
    let A := fun j => p j (update z i a j)
    let B := fun j => p j (update z i b j)
    let C := fun j => mix u (A j) (B j)
    have eq (j : I) (ne : j ≠ i) : A j = B j := by simp [A,B,update_of_ne ne]
    have le : (fun j => p j (z j)) ≤ C := by
      intro j
      by_cases ne : j = i
      · subst j
        simpa only [C,A,B,update_self,u] using ineq
      · simp only [C,A,B,update_of_ne ne,mix]
        exact le_of_eq (by ring)
    have valid : bounded C := by
      intro j
      refine ⟨le_trans (rates j (z j)).1 (le j),?_⟩
      have upper : C j ≤ mix u 1 1 :=
        combine hl hu (rates j (update z i a j)).2 (rates j (update z i b j)).2
      exact upper.trans (le_of_eq (by unfold mix; ring))
    have main := increase mono (fun j => rates j (z j)) valid le L (le_refl seed)
    change _ ≤ box (fun j => mix u (A j) (B j)) F L seed at main
    rw [affine A B F i eq u L clean] at main
    exact main.trans (combine hl hu (il _ left) (ir _ right))

end CubeTree.Race
