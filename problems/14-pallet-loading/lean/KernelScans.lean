import KernelQuick
import KernelLength

/-! Reference cost for the geometric phase of the verifier.
A complete pass over a free set S is charged |S| + 1. A symbol
has an allowance of eight passes, covering the two minima, row filter,
removal filter, size tests and emptiness tests. A reader may stop on
the first bad symbol. Board creation is charged W + H + W*H.

These charges bound the geometric scans. They do not model evaluation
costs for arbitrary-precision arithmetic or for the Lean runtime. -/

namespace PalletLoading.Waste.Quick
open Word Finset Lines

variable {A B u v n K a b : ℕ} {r : Outcome}

def meter (a b : ℕ) : List Letter → Finset Cell → ℕ → Bool × ℕ
  | [], S, n => (decide (S=∅ ∧ n=0),S.card+1)
  | s::tail, S, n =>
    if h : S.Nonempty then
      let p := tile a b (next S h) s
      let T := remove S p
      let m := S.card
      if cost s≤n ∧ T.card+p.w*p.h=m then
        let t := meter a b tail T (n-cost s)
        (t.1,8*(m+1)+t.2)
      else (false,8*(m+1))
    else (false,1)

theorem meter_eq (a b : ℕ) (w : List Letter) (S : Finset Cell) (n : ℕ) :
    (meter a b w S n).1=read a b w S n := by
  induction w generalizing S n with
  | nil => rfl
  | cons s w ih =>
    rw [meter,read]
    split
    · dsimp only
      split
      · rename_i ok
        simp only [decide_eq_true ok,Bool.true_and,ih]
      · rename_i bad
        simp only [decide_eq_false bad,Bool.false_and]
    · rfl

theorem meter_le (a b : ℕ) (w : List Letter) (S : Finset Cell) (n : ℕ) :
    (meter a b w S n).2 ≤ 8*(S.card+1)*(w.length+1) := by
  induction w generalizing S n with
  | nil => simp only [meter,List.length_nil,zero_add,mul_one]; omega
  | cons s w ih =>
    rw [meter,List.length_cons,show 8*(S.card+1)*(w.length+1+1) =
      8*(S.card+1)+8*(S.card+1)*(w.length+1) by ring]
    split
    · rename_i h
      dsimp only
      split
      · let T := remove S (tile a b (next S h) s)
        have bound : T.card ≤ S.card := card_le_card (filter_subset _ _)
        exact Nat.add_le_add_left ((ih T (n-cost s)).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)))) _
      · exact Nat.le_add_right _ _
    · dsimp only
      omega

/-- The board is built from ranges after checking the area and the
symbol count. Invalid requests with a short word skip initialization. -/
def geometry (K : ℕ) (w : List Letter) (Q : Board) : Bool × ℕ :=
  if 0<Q.a ∧ 0<Q.b ∧ Q.W*Q.H=Q.n*(Q.a*Q.b)+K ∧ w.length=Q.n+K then
    let S := range Q.W ×ˢ range Q.H
    let g := meter Q.a Q.b w S Q.n
    (g.1,Q.W+Q.H+S.card+g.2)
  else (false,0)

theorem geometry_eq (K : ℕ) (w : List Letter) (Q : Board) :
    (geometry K w Q).1=check Q.W Q.H Q.a Q.b Q.n K w := by
  have plain (x : ℕ) : axis 0 x=range x := by ext i; simp [axis_mem]
  rw [geometry,check]
  split
  · rename_i ok
    simp only [decide_eq_true ok,Bool.true_and,board,Box.cells,Box.xs,Box.ys,plain,meter_eq]
  · rename_i bad
    simp only [decide_eq_false bad,Bool.false_and]

private theorem numeric (s : ℕ) :
    3*(36*s^3+s)+8*(36*s^3+s+1)*(s+1)≤300*(s+1)^4 := by
  rw [show 300*(s+1)^4 = 3*(36*s^3+s)+8*(36*s^3+s+1)*(s+1)+
    (12*s^4+804*s^3+1792*s^2+1181*s+292) by ring]
  exact Nat.le_add_right _ _

theorem geometry_le (w : List Letter) (Q : Board)
    (ok : Q.Ok K) (small : Q.Small K) :
    (geometry K w Q).2 ≤ 300*(w.length+1)^4 := by
  unfold geometry
  split
  · rename_i guard
    obtain ⟨wp,hp,_,ab,_,_,area⟩ := ok
    have size := small.2.2.2
    have cells := word_area (w:=w) (ab.trans size) size area guard.2.2.2
    have x := Nat.le_mul_of_pos_right Q.W hp
    have y := Nat.le_mul_of_pos_left Q.H wp
    let S := range Q.W ×ˢ range Q.H
    have count : S.card=Q.W*Q.H := by rw [card_product,card_range,card_range]
    refine le_trans ?_ (numeric w.length)
    apply Nat.add_le_add
    · change Q.W+Q.H+S.card ≤ _
      omega
    · refine (meter_le Q.a Q.b w S Q.n).trans ?_
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  · exact Nat.zero_le _

def measured (K : ℕ) (w : List Letter) : Outcome → Bool × ℕ
  | .yes => (decide (w=[]),0)
  | .no => (false,0)
  | .search Q => geometry K w Q

def inspect (A B u v n : ℕ) (code : List Bool) : Bool × ℕ :=
  match parse code with
  | none => (false,0)
  | some w => measured (parameter A B u v n) w (kernel A B u v n)

theorem inspect_eq (A B u v n : ℕ) (code : List Bool) :
    (inspect A B u v n code).1=verify A B u v n code := by
  rw [← run_eq]
  unfold inspect run
  cases parse code with
  | none => rfl
  | some w =>
    dsimp only
    cases kernel A B u v n <;> simp only [test,measured,geometry_eq]

private theorem parsed (v : List Bool) (w : List Letter) (ok : parse v=some w) :
    v.length=2*w.length := by
  match v with
  | [] =>
    simp [parse] at ok
    simp [← ok]
  | [a] => cases a <;> simp [parse] at ok
  | a::b::tail =>
    cases e : parse tail with
    | none => cases a <;> cases b <;> simp [parse,e] at ok
    | some u =>
      have len := parsed tail u e
      cases a <;> cases b <;> simp [parse,e] at ok <;> subst w <;>
        simp only [List.length_cons] <;> omega
termination_by v.length

/-- Valid and invalid codes have the same geometric scan bound. -/
theorem inspect_bound (hu : 0<u) (hv : 0<v) (hn : 0<n) (code : List Bool) :
    (inspect A B u v n code).2 ≤ 300*(code.length+1)^4 := by
  have valid := (correct (A:=A) (B:=B) hu hv hn).1
  unfold inspect
  split
  · exact Nat.zero_le _
  rename_i w e
  have length := parsed code w e
  cases k : kernel A B u v n with
  | no => exact Nat.zero_le _
  | yes => exact Nat.zero_le _
  | search Q =>
    rw [k] at valid
    exact (geometry_le w Q valid.1 valid.2).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- Conditional binary length and geometric scan bounds together. -/
theorem polynomial_scans (hu : 0<u) (hv : 0<v) (hn : 0<n) (C d : ℕ)
    (waste : parameter A B u v n ≤ C*inputBits A B u v n^d) :
    let M := 2332802*C^4*inputBits A B u v n^(d*4)
    RealPacks A B u v n ↔ ∃ code : List Bool,
      code.length≤M ∧ (inspect A B u v n code).1=true ∧
      (inspect A B u v n code).2≤300*(M+1)^4 := by
  constructor
  · intro fit
    obtain ⟨code,small,yes⟩ := (polynomial_waste hu hv hn C d waste).mp fit
    refine ⟨code,small,(inspect_eq _ _ _ _ _ _).trans yes,?_⟩
    exact (inspect_bound hu hv hn code).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right small _) _))
  · rintro ⟨code,_,yes,_⟩
    rw [inspect_eq] at yes
    exact verify_sound hu hv hn yes

#print axioms meter_eq
#print axioms meter_le
#print axioms geometry_eq
#print axioms geometry_le
#print axioms inspect_eq
#print axioms inspect_bound
#print axioms polynomial_scans
end PalletLoading.Waste.Quick
