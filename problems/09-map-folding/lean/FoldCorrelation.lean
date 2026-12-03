import Std

/-!
The comparison identities for the marker orders used to realize the Boolean
quadratic coordinates. Equations (9)–(11) and the affine readout follow
Maksimenko, arXiv:1704.06170.
-/

namespace MapFolding.FoldCorrelation

inductive Marker where
  | odd (i : Nat)
  | even (i : Nat)
  deriving DecidableEq

def Marker.label : Marker → Nat
  | .odd i => 2 * i + 1
  | .even i => 2 * i + 2

def band (bits : Nat → Bool) : Marker → Nat
  | .odd i => if bits i then 0 else 1
  | .even i => if bits i then 2 else 1

/-- Markers are sorted by increasing band, then decreasing label. -/
def before (bits : Nat → Bool) (a b : Marker) : Prop :=
  band bits a < band bits b ∨
    (band bits a = band bits b ∧ b.label < a.label)

instance (bits : Nat → Bool) : DecidableRel (before bits) :=
  fun a b => by unfold before; infer_instance

theorem marker_order (bits : Nat → Bool) :
    (∀ a, ¬ before bits a a) ∧
    (∀ a b c, before bits a b → before bits b c → before bits a c) ∧
    (∀ a b, a ≠ b → before bits a b ∨ before bits b a) := by
  refine ⟨fun a => by simp [before], ?_, ?_⟩
  · intro a b c ab bc
    unfold before at *
    omega
  · intro a b ne
    have labels : a.label ≠ b.label := by
      cases a <;> cases b <;> simp_all [Marker.label] <;> omega
    unfold before
    omega

def comparison {α : Type} (lt : α → α → Prop) [DecidableRel lt] (a b : α) : Int :=
  if lt a b then 1 else 0

def bitValue (b : Bool) : Int := if b then 1 else 0

theorem diagonal (bits : Nat → Bool) (i : Nat) :
    comparison (before bits) (.odd i) (.even i) = bitValue (bits i) := by
  cases h : bits i <;> simp [comparison, before, band, Marker.label, bitValue, h]

/-- The three face equations (9)–(11), followed by the product readout. -/
theorem marker_equations (bits : Nat → Bool) {i j : Nat} (h : i < j) :
    let y := comparison (before bits)
    y (.even i) (.odd j) = 0 ∧
    y (.odd i) (.even i) + y (.even i) (.even j) - y (.odd i) (.even j) = 0 ∧
    y (.odd i) (.odd j) + y (.odd j) (.even j) - y (.odd i) (.even j) = 0 ∧
    y (.odd j) (.even j) - y (.even i) (.even j) = bitValue (bits i) * bitValue (bits j) := by
  have h₁ : ¬ 2 * j + 1 < 2 * i + 2 := by omega
  have h₂ : ¬ 2 * j + 2 < 2 * i + 2 := by omega
  have h₃ : ¬ 2 * j + 2 < 2 * i + 1 := by omega
  have h₄ : ¬ 2 * j + 1 < 2 * i + 1 := by omega
  cases hi : bits i <;> cases hj : bits j <;>
    simp [comparison, before, band, Marker.label, bitValue, hi, hj, h₁, h₂, h₃, h₄]

private theorem comparison_bound {α : Type} (lt : α → α → Prop) [DecidableRel lt]
    (a b : α) : 0 ≤ comparison lt a b ∧ comparison lt a b ≤ 1 := by
  unfold comparison
  split <;> omega

private theorem triangle_lower {α : Type} (lt : α → α → Prop) [DecidableRel lt]
    (trans : ∀ ⦃a b c⦄, lt a b → lt b c → lt a c)
    (total : ∀ a b, a ≠ b → lt a b ∨ lt b a)
    (a b c : α) :
    comparison lt a c ≤ comparison lt a b + comparison lt b c := by
  by_cases ab : lt a b
  · have hAC := (comparison_bound lt a c).2
    have hBC := (comparison_bound lt b c).1
    simp only [comparison, if_pos ab] at *
    omega
  · simp only [comparison, if_neg ab, Int.zero_add]
    by_cases ac : lt a c
    · have bc : lt b c := by
        by_cases eq : a = b
        · simpa only [eq] using ac
        · exact trans ((total _ _ eq).resolve_left ab) ac
      simp [ac, bc]
    · simpa only [if_neg ac] using (comparison_bound lt b c).1

/-- The three face expressions are nonnegative in every strict total order. -/
theorem face_nonnegative {α : Type} (lt : α → α → Prop) [DecidableRel lt]
    (trans : ∀ ⦃a b c⦄, lt a b → lt b c → lt a c)
    (total : ∀ a b, a ≠ b → lt a b ∨ lt b a)
    (oi ei oj ej : α) :
    0 ≤ comparison lt ei oj ∧
    0 ≤ comparison lt oi ei + comparison lt ei ej - comparison lt oi ej ∧
    0 ≤ comparison lt oi oj + comparison lt oj ej - comparison lt oi ej := by
  refine ⟨(comparison_bound lt ei oj).1, ?_, ?_⟩
  · have := triangle_lower lt @trans total oi ei ej
    omega
  · have := triangle_lower lt @trans total oi oj ej
    omega

/-- For any strict total order on four markers, the face equations force the
affine readout to equal the product of the two diagonal coordinates. -/
theorem product_from_face {α : Type} (lt : α → α → Prop) [DecidableRel lt]
    (trans : ∀ ⦃a b c⦄, lt a b → lt b c → lt a c)
    (total : ∀ a b, a ≠ b → lt a b ∨ lt b a)
    (oi ei oj ej : α)
    (e9 : comparison lt ei oj = 0)
    (e10 : comparison lt oi ei + comparison lt ei ej - comparison lt oi ej = 0)
    (e11 : comparison lt oi oj + comparison lt oj ej - comparison lt oi ej = 0) :
    comparison lt oj ej - comparison lt ei ej =
      comparison lt oi ei * comparison lt oj ej := by
  have tri := triangle_lower lt @trans total ei oj ej
  have b1 := comparison_bound lt oi ej
  have b2 := comparison_bound lt oi oj
  have b3 := comparison_bound lt ei ej
  by_cases left : lt oi ei <;> by_cases right : lt oj ej <;>
    simp only [comparison, left, right, if_true, if_false, Int.zero_mul, Int.one_mul] at * <;>
    omega

end MapFolding.FoldCorrelation
