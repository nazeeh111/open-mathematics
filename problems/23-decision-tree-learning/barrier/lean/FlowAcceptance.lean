import Direct.FlowWork

/-! Independent performance and correctness contract. Both labels,
the empty pattern, degree zero and every width limit are included.
The finite variables are edge weights, scores and sets of output patterns.
No oracle for primes, bit cost or hardness assumption is a premise. -/

open Finset
open scoped Classical
noncomputable section
namespace CheckFlow

abbrev Cube (I : Type) := I → Bool

def Stable {I : Type} (f : Cube I → Bool) (S : Finset I) (x : Cube I) :=
  ∀ y, (∀ i ∈ S, y i = x i) → f y = f x

def IsPrime {I : Type} (f : Cube I → Bool) (S : Finset I) (x : Cube I) :=
  Stable f S x ∧ ∀ T ⊂ S, ∃ y, (∀ i ∈ T, y i = x i) ∧ f y ≠ f x

def Degree {I : Type} [DecidableEq I] : ℕ → (Cube I → Bool) → Prop
  | 0, f => ∀ u v, f u = f v
  | a+1, f => ∀ i, Degree a (fun x => f x ^^ f (fun j => if j = i then !(x j) else x j))

open Direct.Primes

variable {I J : Type}

theorem low [DecidableEq I] (f : Cube I → Bool) (a : ℕ) :
    Degree a f ↔ Direct.Oracle.Low a f := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih =>
    rw [Degree,Direct.Oracle.Low]
    exact forall_congr' fun i => ih (Direct.Oracle.diff f i)

theorem exact_prime (f : Cube I → Bool) (S : Finset I) (x : Cube I) :
    IsPrime f S x ↔ Prime f S x := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · intro T sub mono
    by_contra no
    obtain ⟨y,agree,ne⟩ := h.2 T ⟨sub,no⟩
    exact ne (mono y agree)
  intro T proper
  by_contra! all
  exact proper.2 (h.2 _ proper.1 all)

abbrev Pat (I : Type) := Finset I × Cube I

def Q (a : ℕ) : ℝ := (a:ℝ)+2

def kept (a t : ℕ) (m : Pat I → ℝ) (z : Pat I) :=
  z.1.card ≤ t ∧ (Q a)^z.1.card/(2*(Q a+1)^t) ≤ m z

def normalize [DecidableEq I] (P : Finset I) (x : Cube I) : Pat I :=
  (P,fun i => if i ∈ P then x i else false)

def admissible [DecidableEq I] (f : Cube I → Bool) (p z : Pat I) :=
  ¬Stable f p.1 p.2 ∧ p.1.card < z.1.card ∧ z.1.card ≤ p.1.card+9 ∧
  z = normalize z.1 z.2 ∧ p.1 ⊆ z.1 ∧ ∀ i ∈ p.1, z.2 i = p.2 i

variable [Fintype I] [DecidableEq I] {f : Cube I → Bool} {a : ℕ}

omit [Fintype I] in
theorem genuine (p : Pat I) (notFlat : ¬Flat (Direct.Oracle.pin p.1 p.2 f)) :
    ¬Stable f p.1 p.2 := by
  intro h
  apply notFlat
  intro x y
  exact (h (Direct.Oracle.fixBits p.1 p.2 x) (fun _ t => if_pos t)).trans
    (h (Direct.Oracle.fixBits p.1 p.2 y) (fun _ t => if_pos t)).symm

set_option maxHeartbeats 2000000

theorem accepted (h : Degree a f) :
    ∃ (w : Pat I → Pat I → ℝ) (m : ℕ → Pat I → ℝ) (out : ℕ → Finset (Pat I)),
      (∀ p z, 0 ≤ w p z ∧ (w p z ≠ 0 → admissible f p z)) ∧
      (∀ p, ∑ z, w p z * (1/Q a)^z.1.card ≤ (1/Q a)^p.1.card) ∧
      (∀ t z, m t z = (if z = (∅,fun _ => false) then 1 else 0) +
        ∑ p, (if kept a t (m t) p then m t p else 0) * w p z) ∧
      (∀ t z, 0 ≤ m t z ∧ m t z ≤ (Q a)^z.1.card) ∧
      (∀ t k, (univ.filter (fun p => p.1.card = k ∧ kept a t (m t) p)).card ≤
         2*(a+3)^t) ∧
      (∀ t, (∑ k ∈ range (t+1),
          ∑ p ∈ univ.filter (fun p => p.1.card = k ∧ kept a t (m t) p),
            (univ.filter (fun z => w p z ≠ 0)).card) ≤
         (t+1)*(2*(a+3)^t)*(2*Fintype.card I+1)^9) ∧
      (∀ t p, p ∈ out t ↔ kept a t (m t) p ∧ p = normalize p.1 p.2 ∧ IsPrime f p.1 p.2) ∧
      (∀ t P x, normalize P x ∈ out t ↔ P.card ≤ t ∧ IsPrime f P x) := by
  have deg := (low _ _).mp h
  let G := Flow.plan deg
  refine ⟨Flow.send a f,G.score,Flow.results deg,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p z
    refine ⟨Flow.send_nn deg p z,?_⟩
    intro yes
    obtain ⟨nf,lt,le,can,sub,agree⟩ := Flow.support deg yes
    exact ⟨genuine p nf,lt,le,Prod.ext rfl can,sub,agree⟩
  · exact Flow.send_cost deg
  · intro t z
    rw [G.balance t z]
    apply congrArg₂ (· + ·)
    · by_cases same : z = (∅,fun _ => false)
      · have e : z = G.root := same
        rw [if_pos e,if_pos same]
      have e : z ≠ G.root := same
      rw [if_neg e,if_neg same]
    apply sum_congr rfl
    intro p _
    by_cases h : kept a t (G.score t) p
    · rw [if_pos h,G.sent_kept t (show G.kept t p from h)]
      rfl
    rw [if_neg h,G.sent_lost t (show ¬ G.kept t p from h),zero_mul,zero_mul]
  · exact fun t z => ⟨G.score_nonneg t z,G.score_le t z⟩
  · exact Flow.capacity deg
  · exact Flow.update_limit deg
  · intro t p
    rw [exact_prime]
    constructor
    · intro yes
      obtain ⟨_,k,can,pr⟩ := mem_filter.mp yes
      exact ⟨k,Prod.ext rfl can,pr⟩
    rintro ⟨k,can,pr⟩
    exact mem_filter.mpr ⟨mem_univ _,k,congrArg Prod.snd can,pr⟩
  intro t P x
  rw [exact_prime]
  exact Flow.listed deg

#print axioms accepted
#print axioms Flow.short_rules
#print axioms Flow.one_side
#print axioms Flow.plan
#print axioms Flow.Plan.reach
#print axioms Flow.survive
#print axioms Flow.update_limit
#print axioms Flow.equal_search
end CheckFlow
