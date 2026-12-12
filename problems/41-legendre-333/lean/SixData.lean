import Legendre

/-! Exact small calculations for an order-six common image. -/
namespace Legendre.Six

abbrev Tri := ℤ × ℤ × ℤ

def energy (v : Tri) : ℤ := v.1^2 + v.2.1^2 + v.2.2^2

def mass (v : Tri) : ℤ := v.1+v.2.1+v.2.2

def orders (a b c : ℤ) : List Tri :=
  [(a,b,c),(a,c,b),(b,c,a),(b,a,c),(c,a,b),(c,b,a)]

def low : List Tri := orders (-9) (-1) 11
def high : List Tri := orders (-11) 1 11
def digits : List ℤ := [-21,-15,-13,-11,-9,-3,-1,1,3,9,11,13,15,21]
def possible : List ℤ := [3,11,19,163,203,211,243,259,291,299,339,355,395,403]
def good (s : ℤ) : Prop := s%12=1 ∨ s%12=11 ∨ s%12=3 ∨ s%12=9

set_option maxHeartbeats 1200000 in
theorem digit {x : ℤ} (g : good x) (h : x^2 ≤ 446) : x ∈ digits := by
  have a : -21 ≤ x := by nlinarith
  have b : x ≤ 21 := by nlinarith
  unfold good at g
  simp [digits]
  omega

def certificate (x : Tri) : Prop :=
  energy x ∈ possible ∧ (energy x = 203 → x ∈ low) ∧
  (energy x = 243 → x ∈ high)

instance (x : Tri) : Decidable (certificate x) := by unfold certificate; infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem scan3 : digits.all (fun a => digits.all fun b =>
    let c := 1-a-b
    decide (c ∈ digits → energy (a,b,c) ≤ 446 → certificate (a,b,c))) = true := by decide

theorem scan3_apply {v : Tri} (ha : good v.1) (hb : good v.2.1) (hc : good v.2.2)
    (hs : mass v = 1) (he : energy v ≤ 446) : certificate v := by
  rcases v with ⟨a,b,c⟩
  change a+b+c = 1 at hs
  have e : a^2+b^2+c^2 ≤ 446 := he
  have h := digit ha (by dsimp; nlinarith)
  have k := digit hb (by dsimp; nlinarith)
  have j := digit hc (by dsimp; nlinarith)
  have t := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp scan3 a h) b k)
  have eq : 1-a-b = c := by omega
  rw [eq] at t
  exact t j he

theorem energies : possible.all (fun a => possible.all fun b =>
    decide (a+b = 446 → (a=203 ∧ b=243) ∨ (a=243 ∧ b=203))) = true := by decide

theorem classify {v w : Tri} (hv : certificate v) (hw : certificate w)
    (he : energy v + energy w = 446) :
    (v ∈ low ∧ w ∈ high) ∨ (v ∈ high ∧ w ∈ low) := by
  have t := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp energies _ hv.1) _ hw.1)
  rcases t he with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨hv.2.1 a,hw.2.2 b⟩
  · exact Or.inr ⟨hv.2.2 a,hw.2.1 b⟩

theorem shapes (vals : List Tri) (h : vals = low ∨ vals = high) (v : Tri) (hv : v ∈ vals) :
    v.1 ∈ ([-11,-9,-1,1,11] : List ℤ) ∧ v.2.1 ∈ ([-11,-9,-1,1,11] : List ℤ) ∧
    v.2.2 ∈ ([-11,-9,-1,1,11] : List ℤ) ∧ (v.2.1%3≠0 ∨ v.2.2%3≠0) := by
  rcases h with rfl|rfl <;> simp [low,high,orders] at hv <;>
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def signRes (x : ℤ) : Prop := x%12=1 ∨ x%12=11
def allowed (a : Tri) : Prop :=
  signRes a.1 ∧ signRes a.2.1 ∧ signRes a.2.2

def lb (s : ℤ) : ℤ := if s < -3 ∨ 3 < s then 123 else 3

theorem lb_row {p : Tri} (h : p ∈ low ∨ p ∈ high) :
    lb p.1 + lb p.2.1 + lb p.2.2 = 249 := by
  simp [low,high,orders] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem min_sq {a : ℤ} (h : signRes a) :
    1 ≤ a^2 ∧ (a^2 ≥ 121 ∨ (a ≥ -1 ∧ a ≤ 1)) := by
  unfold signRes at h
  have e : a ≤ -11 ∨ a = -1 ∨ a = 1 ∨ a ≥ 11 := by omega
  rcases e with e | rfl | rfl | e
  · constructor
    · nlinarith
    · left; nlinarith
  · decide
  · decide
  · constructor
    · nlinarith
    · left; nlinarith

theorem min_col {v : Tri} (h : allowed v) : lb (mass v) ≤ energy v := by
  have a := min_sq h.1
  have b := min_sq h.2.1
  have c := min_sq h.2.2
  unfold lb mass energy
  split <;> omega

def small : List ℤ := [-13,-11,-1,1,11,13]
def sums : List ℤ := [-11,-9,-1,1,11]
def cols (s : ℤ) : List Tri :=
  if s = -11 then [(-13,1,1),(-11,-1,1),(-11,1,-1),(-1,-11,1),(-1,1,-11),(1,-13,1),(1,-11,-1),(1,-1,-11),(1,1,-13)] else
  if s = -9 then [(-11,1,1),(1,-11,1),(1,1,-11)] else
  if s = -1 then [(-1,-1,1),(-1,1,-1),(1,-1,-1)] else
  if s = 1 then [(-1,1,1),(1,-1,1),(1,1,-1)] else
  if s = 11 then [(-1,-1,13),(-1,1,11),(-1,11,1),(-1,13,-1),(1,-1,11),(1,11,-1),(11,-1,1),(11,1,-1),(13,-1,-1)] else
  []

theorem small_digit {a : ℤ} (h : signRes a) (e : a^2 ≤ 219) : a ∈ small := by
  have l : -14 ≤ a := by nlinarith
  have u : a ≤ 14 := by nlinarith
  unfold signRes at h
  simp [small]
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem all_cols : small.all (fun a => small.all fun b => small.all fun c =>
    decide (a+b+c ∈ sums → a^2+b^2+c^2 ≤ 219 → (a,b,c) ∈ cols (a+b+c))) = true := by decide

theorem get_col {v : Tri} (h : allowed v) (u : mass v ∈ sums) (e : energy v ≤ 219) :
    v ∈ cols (mass v) := by
  unfold energy at e
  have a := small_digit h.1 (by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2])
  have b := small_digit h.2.1 (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2])
  have c := small_digit h.2.2 (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1])
  have t := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all_cols _ a) _ b) _ c)
  exact t u e

def dot (u v : Tri) : ℤ := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

def rot (u : Tri) : Tri := (u.2.1,u.2.2,u.1)

def one (u v w : Tri) : ℤ := dot u v + dot v w + dot w (rot u)
def two (u v w : Tri) : ℤ := dot u w + dot v (rot u) + dot w (rot v)

def signatures : List (ℤ × ℤ) :=
  [(0,4),(6,1),(1,0),(0,0),(3,1),(4,6),(4,0),(0,3),(1,4)]

def accepts (a b : ℤ) : Prop := (a%7,b%7) ∈ signatures

instance (a b : ℤ) : Decidable (accepts a b) := by unfold accepts; infer_instance

def test (t : Tri) (cond : ℤ → ℤ → Bool) : Bool :=
  (cols t.1).all fun u => (cols t.2.1).all fun v => (cols t.2.2).all fun w =>
      cond (one u v w) (two u v w)

end Legendre.Six
