import Golay

/-! For each row of the existence table, check a pair against the
original nonwrapping integer sums and the whole agreement set. -/
namespace SmallGaps
open Golay
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

-- The same population-count identity is used in LagNecessity.lean.
def pop : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,x => x%2+pop m (x/2)

private theorem sum_pop (m x : Nat) :
    ((List.range m).map fun i => if x.testBit i then (-1:Int) else 1).sum =
      (m:Int) - 2*pop m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
    simp only [Function.comp_def,Nat.testBit_succ,ih,pop,Nat.testBit_zero,decide_eq_true_eq]
    split <;> omega

def score (n k x : Nat) : Int :=
  ((n-k : Nat) : Int) - 2*pop (n-k) (x ^^^ (x >>> k))

theorem score_corr (n k x : Nat) : score n k x = corr n k (rowA x) := by
  unfold score corr
  rw [← sum_pop]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm k i]
  unfold rowA
  cases x.testBit i <;> cases x.testBit (i+k) <;> decide


def Exists (m g b : Nat) : Prop :=
  0 < g ∧ g < m ∧ 2^(g-1) ≤ b ∧ b < 2^g ∧
  ∃ x y : Row, binary (2*m) x ∧ binary (2*m) y ∧ complementary (2*m) x y ∧
    x 0 = y 0 ∧ ∀ i < m,
      (x (m+i) = y (m+i) ↔ b.testBit i = true) ∧
      (x (m-1-i) = y (m-1-i) ↔ b.testBit i = false)

def test (m g b x y : Nat) : Bool :=
  decide (0 < g ∧ g < m ∧ 2^(g-1) ≤ b ∧ b < 2^g) &&
  decide (rowA x 0 = rowA y 0) &&
  ((List.range (2*m-1)).all fun i =>
      decide (score (2*m) (i+1) x + score (2*m) (i+1) y = 0)) &&
  ((List.range m).all fun i =>
      decide ((rowA x (m+i) = rowA y (m+i) ↔ b.testBit i = true) ∧
              (rowA x (m-1-i) = rowA y (m-1-i) ↔ b.testBit i = false)))

theorem sign_row (n x : Nat) : binary n (rowA x) := by
  intro i _
  unfold rowA
  split <;> simp

theorem checked {m g b : Nat} (x y : Nat) (h : test m g b x y = true) :
    Exists m g b := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨pos,lt,lo,hi⟩,first⟩,sums⟩,agree⟩ := h
  refine ⟨pos,lt,lo,hi,rowA x,rowA y,sign_row _ _,sign_row _ _,?_,first,agree⟩
  intro k kp kl
  have v := sums (k-1) (by omega)
  rwa [show k-1+1=k by omega,score_corr,score_corr] at v

theorem examples :
    Exists 2 1 1 ∧
    Exists 5 1 1 ∧
    Exists 13 1 1 ∧
    Exists 4 2 3 ∧
    Exists 5 2 2 ∧
    Exists 10 2 3 ∧
    Exists 26 2 3 ∧
    Exists 4 3 5 ∧
    Exists 5 3 6 ∧
    Exists 5 4 11 ∧
    Exists 8 4 15 ∧
    Exists 10 4 12 ∧
    Exists 10 4 14 ∧
    Exists 20 4 15 ∧
    Exists 52 4 15 := by
  exact ⟨checked 8 2 (by decide +kernel),
         checked 772 212 (by decide +kernel),
         checked 60622224 6477200 (by decide +kernel),
         checked 96 172 (by decide +kernel),
         checked 772 172 (by decide +kernel),
         checked 362672 687024 (by decide +kernel),
         checked 1488161216873344 3015438484325248 (by decide +kernel),
         checked 96 202 (by decide +kernel),
         checked 416 652 (by decide +kernel),
         checked 416 826 (by decide +kernel),
         checked 42688 22064 (by decide +kernel),
         checked 369200 683760 (by decide +kernel),
         checked 613392 432592 (by decide +kernel),
         checked 804371580808 295132678024 (by decide +kernel),
         checked 14872703166992810382116767877256 5409706436658828392454599166088 (by decide +kernel)⟩

#print axioms examples
end SmallGaps
