import Direct.PrimeMass

/-! Positive rules on prescribed bits. The support condition enforces both
fresh coordinates and an interval of lengths. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

abbrev Val (I : Type) := Finset I → Input I → ℝ
abbrev Test (I : Type) := Finset I → Input I → Prop

variable {I J : Type} {D E T U P : Finset I} {x y z : Input I} {l h a b : ℕ}
  {q c d v : ℝ} {V W : Val I} {A : Finset J}

def ok (D : Finset I) (l h : ℕ) (T : Finset I) :=
  T ⊆ D ∧ l ≤ T.card ∧ T.card ≤ h

/-- Evaluation of a linear combination of pattern weights. -/
structure Rule (I : Type) where
  eval : Val I → ℝ
  add : ∀ f g, eval (fun T y => f T y + g T y) = eval f + eval g
  mul : ∀ (r : ℝ) f, eval (fun T y => r * f T y) = r * eval f

namespace Rule

variable {R S : Rule I}

def safe (R : Rule I) (D : Finset I) (l h : ℕ) :=
  ∀ f g : Val I, (∀ T y, ok D l h T → f T y ≤ g T y) → R.eval f ≤ R.eval g

theorem nil_val (R : Rule I) : R.eval (fun _ _ => 0) = 0 := by
  simpa only [zero_mul] using R.mul 0 (fun _ _ => 0)

theorem total (R : Rule I) (A : Finset J) (f : J → Val I) :
    R.eval (fun T y => ∑ j ∈ A, f j T y) = ∑ j ∈ A, R.eval (f j) := by
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty,R.nil_val]
  | @insert j A out ih => simp only [sum_insert out,R.add,ih]

theorem right (R : Rule I) (v : ℝ) (f : Val I) :
    R.eval (fun T y => f T y * v) = R.eval f * v := by
  simp only [mul_comm _ v,R.mul]

theorem safe.mono (hR : R.safe D l h) (sub : D ⊆ E) (lo : a ≤ l) (hi : h ≤ b) :
    R.safe E a b := by
  intro f g le
  exact hR _ _ (fun T y t => le T y ⟨t.1.trans sub,lo.trans t.2.1,t.2.2.trans hi⟩)

theorem safe.nn (hR : R.safe D l h) {f : Val I} (pos : ∀ T y, ok D l h T → 0 ≤ f T y) :
    0 ≤ R.eval f :=
  (R.nil_val).ge.trans (hR (fun _ _ => 0) _ pos)

def none : Rule I where
  eval := fun _ => 0
  add := fun _ _ => (zero_add _).symm
  mul := fun _ _ => (mul_zero _).symm

theorem none_safe : (none : Rule I).safe D l h := fun _ _ _ => le_rfl

def atom (T : Finset I) (y : Input I) : Rule I where
  eval := fun f => f T y
  add := fun _ _ => rfl
  mul := fun _ _ => rfl

theorem atom_safe (r : ok D l h T) (y : Input I) : (atom T y).safe D l h :=
  fun _ _ le => le T y r

def times (v : ℝ) (R : Rule I) : Rule I where
  eval := fun f => v * R.eval f
  add := by intro f g; rw [R.add,mul_add]
  mul := by intro r f; rw [R.mul,mul_left_comm]

def plus (R S : Rule I) : Rule I where
  eval := fun f => R.eval f + S.eval f
  add := by intro f g; rw [R.add,S.add]; ring
  mul := by intro r f; rw [R.mul,S.mul,mul_add]

def collect (A : Finset J) (F : J → Rule I) : Rule I where
  eval := fun f => ∑ j ∈ A, (F j).eval f
  add := by intro f g; simp only [Rule.add,sum_add_distrib]
  mul := by intro r f; simp only [Rule.mul,mul_sum]

def thenDo (R : Rule I) (F : Finset I → Input I → Rule I) : Rule I where
  eval := fun f => R.eval (fun T y => (F T y).eval f)
  add := by intro f g; simp only [Rule.add]
  mul := by intro r f; simp only [Rule.mul]

theorem then_safe {F : Finset I → Input I → Rule I} (r : R.safe D l h)
    (next : ∀ T y, ok D l h T → (F T y).safe E a b) : (R.thenDo F).safe E a b :=
  fun f g le => r _ _ fun T y t => next T y t f g le

end Rule

def fee (q : ℝ) : Val I := fun T _ => weightP q T

def agrees (P : Finset I) (x : Input I) (T : Finset I) (y : Input I) :=
  T ⊆ P ∧ Agrees T x y

def reward (P : Finset I) (x : Input I) : Val I :=
  fun T y => if agrees P x T y then 1 else 0

def mark (p : Test I) : Val I := fun T y => if p T y then 1 else 0

theorem reward_nonneg (P T : Finset I) (x y : Input I) : 0 ≤ reward P x T y := by
  unfold reward
  split <;> simp

theorem Rule.safe.reward_nn {R : Rule I} (r : R.safe D l h) (P : Finset I) (x : Input I) :
    0 ≤ R.eval (reward P x) := r.nn fun T y _ => reward_nonneg P T x y

def Supply (D : Finset I) (l h : ℕ) (q c : ℝ) (V : Val I) :=
  ∃ R : Rule I, R.safe D l h ∧ R.eval (fee q) ≤ c ∧ ∀ P x, V P x ≤ R.eval (reward P x)

def Serve (D : Finset I) (l h : ℕ) (q c : ℝ) (p : Test I) :=
  Supply D l h q c (mark p)

variable {p p' : Test I}

theorem Serve.from_rule {R : Rule I} (safe : R.safe D l h)
    (cost : R.eval (fee q) ≤ c)
    (good : ∀ P x, p P x → 1 ≤ R.eval (reward P x)) :
    Serve D l h q c p := by
  refine ⟨R,safe,cost,?_⟩
  intro P x
  rw [mark]
  split
  · exact good P x ‹_›
  exact safe.reward_nn P x

theorem Serve.get (hR : Serve D l h q c p) :
    ∃ R : Rule I, R.safe D l h ∧ R.eval (fee q) ≤ c ∧
    ∀ P x, p P x → 1 ≤ R.eval (reward P x) := by
  obtain ⟨R,safe,cost,good⟩ := hR
  refine ⟨R,safe,cost,?_⟩
  intro P x hp
  simpa only [mark,if_pos hp] using good P x

theorem Supply.relax (s : Supply D l h q c V) (le : c ≤ d)
    (hit : ∀ P x, W P x ≤ V P x) : Supply D l h q d W := by
  obtain ⟨R,r,cost,good⟩ := s
  exact ⟨R,r,cost.trans le,fun P x => (hit P x).trans (good P x)⟩

theorem Serve.relax (s : Serve D l h q c p) (le : c ≤ d)
    (hit : ∀ P x, p' P x → p P x) : Serve D l h q d p' := by
  obtain ⟨R,r,cost,good⟩ := s.get
  exact Serve.from_rule r (cost.trans le) fun P x h => good P x (hit _ _ h)

theorem Serve.widen (s : Serve D l h q c p) (sub : D ⊆ E) (lo : a ≤ l) (hi : h ≤ b) :
    Serve E a b q c p := by
  obtain ⟨R,r,cost,good⟩ := s
  exact ⟨R,r.mono sub lo hi,cost,good⟩

theorem Supply.zero (pos : 0 ≤ c) (bad : ∀ P x, V P x ≤ 0) : Supply D l h q c V :=
  ⟨Rule.none,Rule.none_safe,pos,bad⟩

theorem Serve.zero (pos : 0 ≤ c) (bad : ∀ P x, ¬p P x) : Serve D l h q c p :=
  Serve.from_rule Rule.none_safe pos fun P x hp => (bad P x hp).elim

theorem Supply.scale (s : Supply D l h q c V) (pos : 0 ≤ v) :
    Supply D l h q (v*c) (fun P x => v*V P x) := by
  obtain ⟨R,r,cost,good⟩ := s
  exact ⟨Rule.times v R,fun f g le => mul_le_mul_of_nonneg_left (r _ _ le) pos,
    mul_le_mul_of_nonneg_left cost pos,fun P x => mul_le_mul_of_nonneg_left (good P x) pos⟩

theorem Supply.add (s : Supply D l h q c V) (t : Supply D l h q d W) :
    Supply D l h q (c+d) (fun P x => V P x + W P x) := by
  obtain ⟨R,r,cr,gr⟩ := s
  obtain ⟨S,z,cs,gs⟩ := t
  exact ⟨R.plus S,fun f g le => add_le_add (r f g le) (z f g le),add_le_add cr cs,
    fun P x => add_le_add (gr P x) (gs P x)⟩

theorem Supply.sum {c : J → ℝ} {V : J → Val I}
    (s : ∀ j ∈ A, Supply D l h q (c j) (V j)) :
    Supply D l h q (∑ j ∈ A, c j) (fun P x => ∑ j ∈ A, V j P x) := by
  have existsR : ∀ j, ∃ R : Rule I, j ∈ A →
      R.safe D l h ∧ R.eval (fee q) ≤ c j ∧ ∀ P x, V j P x ≤ R.eval (reward P x) := by
    intro j
    by_cases hj : j ∈ A
    · obtain ⟨R,ok⟩ := s j hj
      exact ⟨R,fun _ => ok⟩
    exact ⟨Rule.none,fun h => (hj h).elim⟩
  choose F hF using existsR
  exact ⟨Rule.collect A F,fun f g le => sum_le_sum fun j hj => (hF j hj).1 _ _ le,
    sum_le_sum fun j hj => (hF j hj).2.1,fun P x => sum_le_sum fun j hj => (hF j hj).2.2 P x⟩

theorem Serve.atom (r : ok D l h T) (y : Input I) :
    Serve D l h q (weightP q T) (fun P x => agrees P x T y) := by
  apply Serve.from_rule (Rule.atom_safe r y) (c := weightP q T) (q := q) (le_refl _)
  intro P x hp
  change 1 ≤ reward P x T y
  exact le_of_eq (if_pos hp).symm

end Direct.Primes.Flow
