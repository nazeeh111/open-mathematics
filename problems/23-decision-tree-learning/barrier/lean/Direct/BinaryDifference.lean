import Barrier.Cube

/-!
Binary degree via iterated differences. The formulation does not
require a multilinear polynomial as input to the learner.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Oracle

variable {I : Type} [DecidableEq I] {d : ℕ}
abbrev Fn (I : Type) := Input I → Bool

def turn (i : I) (x : Input I) : Input I := fun j => if j = i then !(x j) else x j
def diff (f : Fn I) (i : I) : Fn I := fun x => f x ^^ f (turn i x)
def fixBits (S : Finset I) (y x : Input I) : Input I := fun i => if i ∈ S then y i else x i
def pin (S : Finset I) (y : Input I) (f : Fn I) : Fn I := fun x => f (fixBits S y x)

def Low : ℕ → Fn I → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Low d (diff f i)

theorem undo (i : I) (x : Input I) : turn i (turn i x) = x := by
  funext j
  by_cases h : j = i <;> simp [turn,h]

theorem commuteFix (S : Finset I) (y z : Input I) (T : Finset I) (f : Fn I) :
    pin T z (pin S y f) = pin (S ∪ T) (fixBits S y z) f := by
  funext x
  unfold pin
  congr 1
  funext i
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [fixBits,a,b]

theorem constant (d : ℕ) (v : Bool) : Low (I := I) d (fun _ => v) := by
  induction d generalizing v with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    intro i
    exact ih (v ^^ v)

theorem pin_low {f : Fn I} (small : Low d f) (S : Finset I) (y : Input I) :
    Low d (pin S y f) := by
  induction d generalizing f with
  | zero => exact fun _ _ => small _ _
  | succ d ih =>
    intro i
    by_cases h : i ∈ S
    · have e : diff (pin S y f) i = fun _ => false := by
        funext x
        have eq : fixBits S y (turn i x) = fixBits S y x := by
          funext j
          by_cases z : j = i <;> simp [fixBits,turn,z,h]
        simp [diff,pin,eq]
      rw [e]
      exact constant d false
    · have e : diff (pin S y f) i = pin S y (diff f i) := by
        funext x
        have eq : fixBits S y (turn i x) = turn i (fixBits S y x) := by
          funext j
          by_cases z : j = i <;> simp [fixBits,turn,z,h]
        simp [diff,pin,eq]
      rw [e]
      exact ih (small i)

theorem low_xor {f g : Fn I} (a : Low d f) (b : Low d g) :
    Low d (fun x => f x ^^ g x) := by
  induction d generalizing f g with
  | zero =>
    intro x y
    change (f x ^^ g x) = (f y ^^ g y)
    rw [a x y,b x y]
  | succ d ih =>
    intro i
    have e : diff (fun x => f x ^^ g x) i = fun x => diff f i x ^^ diff g i x := by
      funext x
      exact (show ∀ a b c e : Bool, ((a ^^ b) ^^ (c ^^ e)) = ((a ^^ c) ^^ (b ^^ e)) from
        by decide) _ _ _ _
    rw [e]
    exact ih (a i) (b i)

theorem support {f : Fn I} {S : Finset I} (size : S.card ≤ d)
    (locality : ∀ x y, Agrees S x y → f x = f y) : Low d f := by
  induction d generalizing S f with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (by omega)
    exact fun x y => locality x y (by simp [Agrees,h])
  | succ d ih =>
    intro i
    by_cases h : i ∈ S
    · refine ih (S := S.erase i) (by rw [card_erase_of_mem h]; omega) ?_
      intro x y agr
      have other : ∀ j ∈ S, j ≠ i → x j = y j :=
        fun j hj ne => agr j (mem_erase.mpr ⟨ne,hj⟩)
      by_cases e : x i = y i
      · have u : Agrees S x y := by
          intro j hj
          by_cases z : j = i
          · exact z.symm ▸ e
          exact other j hj z
        have v : Agrees S (turn i x) (turn i y) := by
          intro j hj
          simp only [turn,u j hj]
        rw [diff,locality _ _ u,locality _ _ v]
        rfl
      · have op : x i = !(y i) := by cases a : x i <;> cases b : y i <;> simp_all
        have u : Agrees S x (turn i y) := by
          intro j hj
          by_cases z : j = i
          · simpa [turn,z] using op
          simpa [turn,z] using other j hj z
        have v : Agrees S (turn i x) y := by
          intro j hj
          by_cases z : j = i
          · simp [turn,z,op]
          simpa [turn,z] using other j hj z
        simp only [diff,locality _ _ u,locality _ _ v,Bool.xor_comm]
    · have e : diff f i = fun _ => false := by
        funext x
        have same : Agrees S x (turn i x) := by
          intro j hj
          have ne : j ≠ i := by rintro rfl; exact h hj
          simp [turn,ne]
        simp [diff,locality _ _ same]
      rw [e]
      exact constant d false

variable [Fintype I]

/-- Constancy tested only on edges implies global constancy. -/
theorem edges {f : Fn I} (h : ∀ i x, diff f i x = false) (x y : Input I) :
    f x = f y := by
  have eq : ∀ S : Finset I, f (fixBits S y x) = f x := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1
    | @insert i S hi ih =>
      rw [← ih]
      by_cases e : x i = y i
      · congr 1
        funext j
        by_cases jh : j = i <;> simp [fixBits,jh,hi,e]
      have ne : (!(x i)) = y i := by cases a : x i <;> cases b : y i <;> simp_all
      have step : fixBits (insert i S) y x = turn i (fixBits S y x) := by
        funext j
        by_cases jh : j = i <;> simp [fixBits,turn,jh,hi,ne]
      rw [step]
      have v := h i (fixBits S y x)
      unfold diff at v
      exact ((show ∀ a b : Bool, (a ^^ b) = false → b = a by decide) _ _ v)
  rw [← eq univ]
  congr 1
  funext j
  simp [fixBits]

def ones (f : Fn I) := univ.filter fun x => f x = true

omit [DecidableEq I] in
theorem inv_bound {X : Type} [Fintype X] (T : X → X) (p : X → Bool)
    (tt : ∀ x, T (T x) = x) :
    (univ.filter fun x => (p x ^^ p (T x)) = true).card ≤
      2 * (univ.filter fun x => p x = true).card := by
  let A := univ.filter fun x => p x = true
  have sub : (univ.filter fun x => (p x ^^ p (T x)) = true) ⊆ A ∪ A.image T := by
    intro x hx
    have v := (mem_filter.mp hx).2
    by_cases h : p x = true
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have e : p (T x) = true := by simpa [h] using v
    exact mem_union_right _ (mem_image.mpr ⟨T x,mem_filter.mpr ⟨mem_univ _,e⟩,tt x⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem weight {f : Fn I} (small : Low d f) (has : ∃ x, f x = true) :
    Fintype.card (Input I) ≤ 2^d * (ones f).card := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := has
    have all : ∀ y, f y = true := fun y => (small y x).trans hx
    simp [ones,all]
  | succ d ih =>
    by_cases h : ∃ i x, diff f i x = true
    · obtain ⟨i,x,hx⟩ := h
      have a := ih (small i) ⟨x,hx⟩
      have b : (ones (diff f i)).card ≤ 2 * (ones f).card :=
        inv_bound (turn i) f (undo i)
      rw [pow_succ,mul_assoc]
      exact a.trans (Nat.mul_le_mul_left _ b)
    · obtain ⟨x,hx⟩ := has
      push_neg at h
      have v : ∀ i y, diff f i y = false := by simpa using h
      have all : ∀ y, f y = true := fun y => (edges v y x).trans hx
      have e : ones f = univ := by ext y; simp [ones,all]
      rw [e,card_univ]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))

end Direct.Oracle
