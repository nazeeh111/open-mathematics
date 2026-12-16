import Direct.Cover
import Mathlib.Tactic.GCongr

/-! The public tests can be constructed without solving the full
formula. Keep the attainable projections of one message, adding one
binary column at a time. Every stage is a set, not a list with repeated
representations. -/

open Finset

namespace Direct.Columns

variable {V Y : Type} [DecidableEq V] [AddCommGroup Y] [DecidableEq Y]

def unit (v : V) : V → Bit := fun i => if i = v then 1 else 0

def extend (col : V → Y) : List V → Finset Y
  | [] => {0}
  | v::vs => let T := extend col vs
             T ∪ T.image (fun y => y + col v)

theorem mem_extend (L : (V → Bit) → Y) (add : ∀ x y, L (x+y) = L x + L y)
    (vs : List V) (y : Y) :
    y ∈ extend (fun v => L (unit v)) vs ↔
      ∃ x, (∀ i ∉ vs, x i = 0) ∧ L x = y := by
  have zero : L 0 = 0 := by
    have h := add 0 0
    rw [zero_add] at h
    exact add_left_cancel (show L 0 + L 0 = L 0 + 0 by rw [← h,add_zero])
  induction vs generalizing y with
  | nil =>
    rw [extend,mem_singleton]
    constructor
    · intro h; exact ⟨0,fun _ _ => rfl,zero.trans h.symm⟩
    rintro ⟨x,h,rfl⟩
    have ex : x = 0 := funext fun i => h i (by simp)
    rw [ex,zero]
  | cons v vs ih =>
    simp only [extend,mem_union,mem_image]
    constructor
    · rintro (old | ⟨z,hz,rfl⟩)
      · obtain ⟨x,h,eq⟩ := (ih y).mp old
        exact ⟨x,fun i hi => h i (fun hin => hi (List.mem_cons_of_mem _ hin)),eq⟩
      obtain ⟨x,h,rfl⟩ := (ih z).mp hz
      refine ⟨x+unit v,?_,add _ _⟩
      intro i hi
      simp only [List.mem_cons,not_or] at hi
      simp [unit,hi.1,h _ hi.2]
    rintro ⟨x,h,rfl⟩
    let z : V → Bit := fun i => if i = v then 0 else x i
    have support : ∀ i ∉ vs, z i = 0 := by
      intro i hi
      by_cases hv : i = v
      · simp [z,hv]
      simp [z,hv,h i (by simp [hi,hv])]
    have seen := (ih (L z)).mpr ⟨z,support,rfl⟩
    by_cases hv : x v = 0
    · have eq : z = x := by
        funext i
        by_cases hi : i = v <;> simp [z,hi,hv]
      exact .inl (eq ▸ seen)
    have bit : x v = 1 := (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hv
    have eq : z + unit v = x := by
      funext i
      by_cases hi : i = v <;> simp [z,unit,hi,bit]
    exact .inr ⟨L z,seen,(add z (unit v)).symm.trans (congrArg L eq)⟩

end Direct.Columns

namespace Direct.Scheme

variable {V P B L A I C : Type} (G : Scheme V P B L A I)
    (cs : C → Clause V) (S : Finset B) (D : Finset C)

abbrev Pattern (I : Type) (S : Finset B) (D : Finset C) :=
  (S → I → Bit) × (D → Bit × Bit × Bit)

def project (x : V → Bit) : Pattern I S D :=
  (fun b => G.word b.val x, fun c =>
    (x (cs c.val).1.1,x (cs c.val).2.1.1,x (cs c.val).2.2.1))

def matchesTest (M : Finset (Row B L A)) (p : Pattern I S D) : Prop :=
  (∀ b : S, ∀ i, (b.val,i,G.table (p.1 b) i) ∈ M) ∧
  ∀ c : D, (p.2 c).1 = (cs c.val).1.2 ∨ (p.2 c).2.1 = (cs c.val).2.1.2 ∨
    (p.2 c).2.2 = (cs c.val).2.2.2

theorem project_add (linear : ∀ x y i, G.code (x+y) i = G.code x i + G.code y i)
    (x y : V → Bit) :
    G.project cs S D (x+y) = G.project cs S D x + G.project cs S D y := by
  refine Prod.ext ?_ ?_
  · funext b i
    exact linear _ _ _
  rfl

theorem reads (M : Finset (Row B L A)) (x : V → Bit) :
    G.matchesTest cs S D M (G.project cs S D x) ↔
      Pass (G.allows M) S x ∧ ∀ c ∈ D, Sat (cs c) x := by
  simp only [matchesTest,project,Pass,allows,row,Sat,Subtype.forall]

variable [DecidableEq V] [Fintype I]

def publicColumn (v : V) : Pattern I S D := G.project cs S D (Columns.unit v)

def attainable (vs : List V) := Columns.extend (G.publicColumn cs S D) vs

theorem reachable (vs : List V) (all : ∀ v, v ∈ vs)
    (linear : ∀ x y i, G.code (x+y) i = G.code x i + G.code y i)
    (y : Pattern I S D) :
    y ∈ G.attainable cs S D vs ↔ ∃ x, G.project cs S D x = y := by
  simpa only [attainable,publicColumn,all,not_true_eq_false,IsEmpty.forall_iff,
    implies_true,true_and] using
    Columns.mem_extend _ (G.project_add cs S D linear) vs y

theorem test_iff (vs : List V) (all : ∀ v, v ∈ vs)
    (linear : ∀ x y i, G.code (x+y) i = G.code x i + G.code y i)
    (M : Finset (Row B L A)) (z : ℕ) :
    G.Impossible cs z (S,D,M) ↔
      S.card ≤ z ∧ D.card ≤ z ∧ (∀ r ∈ M, r.1 ∈ S) ∧
        ¬ ∃ y ∈ G.attainable cs S D vs, G.matchesTest cs S D M y := by
  have spec : (∃ y ∈ G.attainable cs S D vs, G.matchesTest cs S D M y) ↔
      ∃ x, Pass (G.allows M) S x ∧ ∀ c ∈ D, Sat (cs c) x := by
    constructor
    · rintro ⟨y,h,ok⟩
      obtain ⟨x,rfl⟩ := (G.reachable cs S D vs all linear y).mp h
      exact ⟨x,(G.reads cs S D M x).mp ok⟩
    rintro ⟨x,ok⟩
    exact ⟨_,(G.reachable cs S D vs all linear _).mpr ⟨x,rfl⟩,(G.reads cs S D M x).mpr ok⟩
  rw [spec]
  rfl

theorem state_bound {z : ℕ} (blocks : S.card ≤ z) (clauses : D.card ≤ z)
    (stage : List V) :
    (Columns.extend (G.publicColumn cs S D) stage).card ≤
      2^(z*Fintype.card I + 3*z) := by
  classical
  apply (card_le_univ _).trans
  simp only [Pattern,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Bit,ZMod.card]
  have eight : (2:ℕ)*(2*2) = 2^3 := by decide
  rw [eight,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm (Fintype.card I)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ blocks) (Nat.mul_le_mul_left _ clauses)

end Direct.Scheme
