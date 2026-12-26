import Monotone.Reset

/-! An exact edge-cost optimum when the entries of the table remain strictly
biased toward true after any one test. Children may requery older coordinates. -/
namespace CubeTree.Reset
variable {I : Type} [DecidableEq I] [Fintype I]

def majority (f : Rule I) : Prop :=
  dist f (fun _ => true) < dist f (fun _ => false)

def positive (f : Rule I) : Prop :=
  majority f ∧ ∀ i b, majority (sectionAt f i b)

def permitted : {d : ℕ} → Plan I d → Prop
| _, .stop _ => True
| _ + 1, .step _ g h a b =>
    (positive g ∨ g = fun _ => false) ∧ (positive h ∨ h = fun _ => false) ∧
    permitted a ∧ permitted b

def allTrue : {d : ℕ} → Plan I d → Prop
| _, .stop b => b = true
| _ + 1, .step _ _ _ a b => allTrue a ∧ allTrue b

theorem edge_floor {d : ℕ} {p : Plan I d} {g h : Rule I}
    (bias : majority g) (bank : positive h ∨ h = fun _ => false)
    (ih : positive h → 2^d * dist h (fun _ => true) ≤ charge p h ∧
       (charge p h ≤ 2^d * dist h (fun _ => true) → allTrue p)) :
    2^d * dist g (fun _ => true) ≤ 2^d * dist g h + charge p h ∧
    (2^d * dist g h + charge p h ≤ 2^d * dist g (fun _ => true) → allTrue p) := by
  rcases bank with ok | rfl
  · have tri := Nat.mul_le_mul_left (2^d) (triangle g h (fun _ => true))
    rw [mul_add] at tri
    obtain ⟨lb,eq⟩ := ih ok
    exact ⟨by omega,fun e => eq (by omega)⟩
  · have gap := Nat.mul_lt_mul_of_pos_left bias (Nat.pow_pos (by decide : 0 < 2) (n:=d))
    exact ⟨by omega,fun _ => False.elim (by omega)⟩

theorem score_floor {d : ℕ} (p : Plan I d) (g : Rule I)
    (ok : permitted p) (bias : positive g) :
    2^d * dist g (fun _ => true) ≤ charge p g ∧
       (charge p g ≤ 2^d * dist g (fun _ => true) → allTrue p) := by
  induction p generalizing g with
  | @stop d v =>
    cases v with
    | true => simp [charge,allTrue]
    | false =>
      have gap := Nat.mul_lt_mul_of_pos_left bias.1 (Nat.pow_pos (by decide : 0 < 2) (n:=d))
      rw [charge]
      exact ⟨gap.le,fun e => False.elim (by omega)⟩
  | @step d i h k a b left right =>
    obtain ⟨u,v,hu,hv⟩ := ok
    obtain ⟨al,ae⟩ := edge_floor (p:=a) (bias.2 i false) u (left h hu)
    obtain ⟨bl,be⟩ := edge_floor (p:=b) (bias.2 i true) v (right k hv)
    have twice := halves g (fun _ => true) i
    change dist (sectionAt g i false) (fun _ => true) +
      dist (sectionAt g i true) (fun _ => true) = _ at twice
    rw [pow_succ,mul_assoc,← twice,mul_add,charge,mul_add]
    exact ⟨by omega, fun _ => ⟨ae (by omega),be (by omega)⟩⟩

theorem optimum {d : ℕ} (p : Plan I d) (g : Rule I)
    (ok : permitted p) (bias : positive g)
    (best : charge p g ≤ charge (.stop (d:=d) true) g) : allTrue p :=
  (score_floor p g ok bias).2 (by simpa [charge] using best)

/-- The same lower bound constrains a proposed assignment of table
entries to the nodes of any comparison tree. -/
theorem comparison_gap {d : ℕ} (p : Plan I d) (f : Rule I)
    (ok : permitted p) (bias : positive f) (compatible : named p f) :
    2^d * dist f (fun _ => true) ≤ risk p f + 2 * penalty p f f :=
  (score_floor p f ok bias).1.trans
    ((Nat.le_add_left _ _).trans (charge_bound p f f compatible))

end CubeTree.Reset
