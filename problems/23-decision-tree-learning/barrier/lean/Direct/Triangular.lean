import Direct.OracleDNF

/-! Direct construction of a triangular-depth tree. A disjoint formula
is only a hypothesis in the finite results about hidden formulas. -/

open UniformBarrier Finset
open scoped Classical
noncomputable section

namespace Direct.Oracle

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {P : J → Finset I} {v : J → Input I} {f : Fn I} {w : ℕ}

def Narrow (w : ℕ) (f : Fn I) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (S : A → Finset I) (y : A → Input I), Formula w f S y

omit [Fintype I] [DecidableEq I] in
theorem narrow (h : Formula w f P v) : Narrow w f := ⟨J,inferInstance,P,v,h⟩

omit [Fintype I] [Fintype J] in
theorem meet (h : Formula w f P v) (i : J) (live : (P i).Nonempty)
    (j : J) : (P j ∩ P i).Nonempty := by
  by_contra empty
  let x := fixBits (P i) (v i) (v j)
  have a : truth P v i x := by
    intro k hk
    simp [x,fixBits,hk]
  have b : truth P v j x := by
    intro k hk
    have ne : k ∉ P i := fun hi => empty ⟨k,mem_inter.mpr ⟨hk,hi⟩⟩
    simp [x,fixBits,ne]
  have eq := h.2.1 x i j a b
  subst j
  exact empty (by simpa using live)

omit [Fintype I] in
theorem reduces (h : Formula (w+1) f P v) (T : Finset I) (y : Input I)
    (hits : ∀ j, (P j ∩ T).Nonempty) :
    Narrow w (pin T y f) := by
  let L := fun j => Agrees (P j ∩ T) y (v j)
  let Q : Subtype L → Finset I := fun j => P j.val \ T
  let val : Subtype L → Input I := fun j => v j.val
  have match_iff (j : Subtype L) (x : Input I) :
      truth Q val j x ↔ truth P v j.val (fixBits T y x) := by
    constructor
    · intro yes k hk
      by_cases e : k ∈ T
      · simpa [fixBits,e] using j.property k (mem_inter.mpr ⟨hk,e⟩)
      · simpa [fixBits,e] using (yes k (mem_sdiff.mpr ⟨hk,e⟩) : x k = v j.val k)
    · intro yes k hk
      obtain ⟨mem,ne⟩ := mem_sdiff.mp hk
      simpa [fixBits,ne,val] using yes k mem
  refine ⟨Subtype L,inferInstance,Q,val,?_,?_,?_⟩
  · intro j
    obtain ⟨k,hk⟩ := hits j.val
    have lt : Q j ⊂ P j.val := by
      refine ⟨fun i hi => (mem_sdiff.mp hi).1,fun sub => ?_⟩
      obtain ⟨a,b⟩ := mem_inter.mp hk
      exact (mem_sdiff.mp (sub a)).2 b
    exact Nat.le_of_lt_succ ((card_lt_card lt).trans_le (h.1 _))
  · intro x i j hi hj
    exact Subtype.ext (h.2.1 _ _ _ ((match_iff _ _).mp hi) ((match_iff _ _).mp hj))
  · intro x
    rw [pin,h.2.2]
    constructor
    · rintro ⟨j,hj⟩
      have active : L j := by
        intro i hi
        obtain ⟨a,b⟩ := mem_inter.mp hi
        simpa [fixBits,b] using hj i a
      exact ⟨⟨j,active⟩,(match_iff _ x).mpr hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨j.val,(match_iff _ x).mp hj⟩

def triangular : ℕ → ℕ
  | 0 => 0
  | w+1 => w+1+triangular w

theorem closed_form (w : ℕ) : 2*triangular w = w*(w+1) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [triangular,mul_add,ih]
    ring

theorem compiles (h : Narrow w f) :
    ∃ t : UniformBarrier.Tree I, height t ≤ triangular w ∧ ∀ x, t.run x = f x := by
  induction w generalizing f with
  | zero =>
    obtain ⟨A,inst,S,y,form⟩ := h
    have flat : ∀ x y, f x = f y := (formula_bounds form).1
    exact ⟨.leaf (f (fun _ => false)),le_rfl,fun _ => flat _ _⟩
  | succ w ih =>
    obtain ⟨A,inst,S,y,form⟩ := h
    by_cases non : ∃ i, (S i).Nonempty
    · obtain ⟨i,live⟩ := non
      have each : ∀ a : Input I, ∃ t : UniformBarrier.Tree I,
          height t ≤ triangular w ∧ ∀ x, t.run x = pin (S i) a f x :=
        fun a => ih (reduces form (S i) a (meet form i live))
      choose trees low ok using each
      refine ⟨segment trees (fun _ => false) (S i).toList,?_,?_⟩
      · apply (segment_cost _ _ _ _ low).trans
        rw [length_toList,triangular]
        exact Nat.add_le_add_right (form.1 i) _
      · intro x
        rw [segment_run,toList_toFinset,ok,restrict_run]
    · have e : ∀ i, S i = ∅ := fun i =>
        not_nonempty_iff_eq_empty.mp (fun t => non ⟨i,t⟩)
      have flat : ∀ x y, f x = f y :=
        (formula_bounds (P := S) (v := y) (w := 0) (f := f)
          ⟨by simp [e],form.2⟩).1
      exact ⟨.leaf (f (fun _ => false)),Nat.zero_le _,fun _ => flat _ _⟩

end Direct.Oracle
