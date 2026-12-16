import TableauProgram

/-! A computation tableau whose clauses depend only on the input
length. Time indices T+i name input bits and never collide with a
choice made during the first T steps. -/
namespace ThreeRows.Bounded.Tableau
open Bits

def inputKey (T i : Nat) := (Key.bit (T+i)).id

def Writes (w : Word) (T : Nat) (v : Valuation) :=
  ∀ i : Fin w.size, v (inputKey T i.val) = w[i.val]

def Universal (m : Machine) (n T : Nat) (v : Valuation) :=
  On v (.head 0 0 m.start.val) ∧
  (∀ i, i < n → ∀ b : Bool, v (inputKey T i) = b →
    On v (.cell 0 i (m.initial (some b)).val)) ∧
  (∀ i, i < n+T+1 → ¬ i < n → On v (.cell 0 i (m.initial none).val)) ∧
  (∀ t, t < T → ∀ i, i < n+T+1 → ∀ q a,
    Transitions m v (n+T+1) t i q a) ∧
  (∀ i, i < n+T+1 → ∀ q : Fin m.states, m.final q = false →
    v (Key.head T i q.val).id = false)

theorem fixed_input (m : Machine) (w : Word) (T : Nat) (v : Valuation) (hw : Writes w T v) :
    Universal m w.size T v ↔ Constraints m w T v := by
  refine ⟨fun h => ⟨h.1,?_,h.2.2.2⟩,fun h => ⟨h.1,?_,?_,h.2.2⟩⟩
  · intro i hi
    by_cases e : i < w.size
    · rw [Array.getElem?_eq_getElem e]
      exact h.2.1 i e _ (hw ⟨i,e⟩)
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt e)]
      exact h.2.2.1 i hi e
  · intro i e b eq
    have same : b = w[i] := eq.symm.trans (hw ⟨i,e⟩)
    have y := h.2.1 i (by unfold span; omega)
    rw [Array.getElem?_eq_getElem e] at y
    rw [same]
    exact y
  · intro i hi e
    have y := h.2.1 i hi
    rwa [Array.getElem?_eq_none (Nat.le_of_not_lt e)] at y

theorem unchanged {m : Machine} {w : Word} {T : Nat} {b c : Nat → Bool}
    (h : ∀ i, i < T → b i = c i) : m.run w b T = m.run w c T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [Machine.run,Machine.run,ih (fun i hi => h i (by omega)),h t (by omega)]

theorem universal_iff (m : Machine) (w : Word) (p : Poly) :
    let T := p.atN w.size
    m.language p w ↔ ∃ v, Universal m w.size T v ∧ Writes w T v := by
  let T := p.atN w.size
  constructor
  · rintro ⟨b,good⟩
    let c := fun i => if i < T then b i else w[i-T]?.getD false
    have hw : Writes w T (witness m w c) := by
      intro i
      unfold inputKey
      rw [bit_at]
      simp [c,show ¬ T + i.val < T by omega,Nat.add_sub_cancel_left,Array.getElem?_eq_getElem i.isLt]
    have e : m.run w c T = m.run w b T :=
      unchanged (fun i hi => if_pos hi)
    have ok : m.final (m.run w c T).state = true := by rw [e]; exact good
    exact ⟨_,(fixed_input m w T _ hw).mpr (complete m w c ok),hw⟩
  · rintro ⟨v,y,ok⟩
    exact ⟨_,sound ((fixed_input m w _ _ ok).mp y)⟩

theorem link {X : Type} {ρ : X → State} {a c : X → Nat}
    (h : Calc ρ a) (b : Bool) (g : Calc ρ c) :
    Represents ρ (fun x v => v (a x) = b → v (c x) = true) := by
  have t := DrawLit.sign h (!b)
  apply (three t t (DrawLit.sign g true)).congr
  intro x v
  cases e : v (a x) <;> cases b <;> simp [TrueAt,e]

theorem printable_universal (m : Machine) (p : Poly) :
    Represents reader (fun w => Universal m w.size (p.atN w.size)) := by
  have clk := poly_calc p length_calc
  have width := (length_calc.add clk).add (Calc.k _ 1)
  unfold Universal
  refine Represents.and (unit_clause (Calc.k _ (Key.head 0 0 m.start.val).id) true)
    (Represents.and ?_ (Represents.and ?_ (Represents.and ?_ ?_)))
  · apply Represents.forall_lt length_calc
    apply both
    intro b
    exact link (bit_id (clk.up.add (Calc.index reader))) b
      (cell_id (Calc.k _ 0) (Calc.index _) (Calc.k _ (m.initial (some b)).val))
  · apply Represents.forall_lt width
    exact Represents.cond ((Calc.index _).lt length_calc.up).not
      (unit_clause (cell_id (Calc.k _ 0) (Calc.index _)
        (Calc.k _ (m.initial none).val)) true)
  · apply Represents.forall_lt clk
    apply Represents.forall_lt width.up
    apply Represents.fin
    intro q
    apply Represents.fin
    intro a
    exact step_clauses m q a width.up.up (Calc.index reader).up (Calc.index _)
  · apply Represents.forall_lt width
    apply Represents.fin
    intro q
    exact Represents.cond (Test.const _ (m.final q = false))
      (unit_clause (head_id clk.up (Calc.index _) q.val) false)

end ThreeRows.Bounded.Tableau
