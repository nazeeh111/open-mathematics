import Direct.Public
import Direct.Cover

/-! Small families of explicitly checkable input assignments.
Only the projections depend on the system and candidate rows. -/

open Finset
open scoped BigOperators Classical

namespace Direct.Scheme

variable {V P I B L A C : Type} (G : Scheme V P B L A I)
  {j e l t z K : ℕ}

/-- The recipe fixes all linear forms before trying center bits.
Neither the formula nor any solution is an input to this relation. -/
def Recipe (l t : ℕ) (U : Finset (Row B L A)) (F : V → Fin j → Bit) : Prop :=
  ∃ (center : Fin j → P) (rep : P → Fin j) (R : V → Finset P),
    F = (fun v => assigned (R v) rep) ∧
    (∀ v x, x v = ∑ i ∈ R v, G.code x i) ∧ (∀ v, (R v).card ≤ l) ∧
    ∀ v, ∀ i ∈ R v, ∃ S : Finset B, S.card ≤ t ∧
      ∀ x, Pass (G.allows U) S x → G.code x i = G.code x (center (rep i))

/-- On failure to find a recipe the implementation may give a
default matrix. All candidates are tested against all clauses. -/
def Valid (j K l t : ℕ) (f : Finset (Row B L A) → V → Fin j → Bit) : Prop :=
  ∀ U, U.card ≤ K →
    (∃ F : V → Fin j → Bit, G.Recipe l t U F) → G.Recipe l t U (f U)


theorem has_valid (j K l t : ℕ) :
    ∃ f, G.Valid j K l t f := by
  let f := fun M => if h : ∃ F : V → Fin j → Bit, G.Recipe l t M F then Classical.choose h else 0
  refine ⟨f,fun M _ h => ?_⟩
  simpa only [f,dif_pos h] using Classical.choose_spec h

theorem make_recipe (repairs : G.Repairs e l) (links : G.Links K e t j)
    (U : Finset (Row B L A)) (size : U.card ≤ K) :
    ∃ F : V → Fin j → Bit, G.Recipe l t U F := by
  obtain ⟨erase,center,rep,small,path⟩ := links U size
  choose R short disjoint repair using repairs erase small
  exact ⟨_,center,rep,R,rfl,repair,short,fun v i hi => path i (disjoint v i hi)⟩

variable [Fintype B] [Fintype L] [Fintype A] [Fintype C]
    [DecidableEq B] [DecidableEq L] [DecidableEq A]

theorem recipe_solves (cs : C → Clause V) (U : Finset (Row B L A))
    (F : V → Fin j → Bit) (recipe : G.Recipe l t U F)
    (roomB : (j+1)^3 * (3*(l*t)) ≤ z) (roomC : (j+1)^3 ≤ z)
    (meet : ∀ a, ∃ r ∈ U, r ∈ G.incidence cs z a) :
    ∃ y, ∀ c, Sat (cs c) (forms F y) := by
  obtain ⟨center,rep,R,rfl,repair,short,path⟩ := recipe
  exact G.decode cs U meet center rep R repair short path (by simpa using roomB) (by simpa using roomC)

end Direct.Scheme

namespace Direct

variable {V R C : Type} {j : ℕ} [Fintype C]

def vectors : (j : ℕ) → List (Fin j → Bit)
  | 0 => [Fin.elim0]
  | j+1 => (vectors j).map (Fin.cons 0) ++ (vectors j).map (Fin.cons 1)

theorem vectors_length (d : ℕ) : (vectors d).length = 2^d := by
  induction d
  · simp [vectors]
  rename_i d ih
  simp [vectors,ih,pow_succ,mul_two]

theorem vectors_all (d : ℕ) (y : Fin d → Bit) : y ∈ vectors d := by
  induction d
  · simp [vectors,Subsingleton.elim y (Fin.elim0 : Fin 0 → Bit)]
  rename_i d ih
  have bits := (show ∀ w : Bit, w = 0 ∨ w = 1 by decide) (y 0)
  rw [vectors,List.mem_append]
  rcases bits with h | h
  · exact Or.inl (List.mem_map.mpr ⟨Fin.tail y,ih _,by rw [← h, Fin.cons_self_tail]⟩)
  exact Or.inr (List.mem_map.mpr ⟨Fin.tail y,ih _,by rw [← h, Fin.cons_self_tail]⟩)

/-- Enumerate the center words separately for every candidate. -/
def trials (f : R → V → Fin j → Bit) (rows : List R) : List (V → Bit) :=
  rows.flatMap fun U => (vectors j).map (forms (f U))

def acceptsWord (cs : C → Clause V) (x : V → Bit) : Bool :=
  decide (∀ c, x (cs c).1.1 = (cs c).1.2 ∨ x (cs c).2.1.1 = (cs c).2.1.2 ∨
    x (cs c).2.2.1 = (cs c).2.2.2)

def search (cs : C → Clause V) (f : R → V → Fin j → Bit) (rows : List R) :
    Option (V → Bit) :=
  (trials f rows).find? (acceptsWord cs)

theorem trials_size (f : R → V → Fin j → Bit) (rows : List R) :
    (trials f rows).length = rows.length * 2^j := by
  induction rows
  · simp [trials]
  rename_i U tail ih
  simp only [trials,List.flatMap_cons,List.length_append,List.length_map,vectors_length,List.length_cons,Nat.succ_mul] at ih ⊢
  omega

theorem never_wrong (cs : C → Clause V) (f : R → V → Fin j → Bit)
    (rows : List R) {x : V → Bit} (found : search cs f rows = some x) :
    ∀ c, Sat (cs c) x := by
  have h : acceptsWord cs x = true := List.find?_some found
  simpa only [acceptsWord,decide_eq_true_eq,Sat] using h

theorem find_from (cs : C → Clause V) (f : R → V → Fin j → Bit)
    (rows : List R) (U : R) (hu : U ∈ rows) (y : Fin j → Bit)
    (hy : ∀ c, Sat (cs c) (forms (f U) y)) :
    (search cs f rows).isSome = true := by
  have hin : forms (f U) y ∈ trials f rows := List.mem_flatMap.mpr ⟨U,hu,List.mem_map.mpr ⟨y,vectors_all _ y,rfl⟩⟩
  have hw : acceptsWord cs (forms (f U) y) = true := by simpa only [acceptsWord,decide_eq_true_eq,Sat] using hy
  apply List.find?_isSome.mpr
  exact ⟨_,hin,hw⟩

end Direct
