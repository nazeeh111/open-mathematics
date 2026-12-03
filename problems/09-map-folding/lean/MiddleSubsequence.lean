import OrderCNF
import ClauseBank

namespace MapFolding.MiddleSubsequence

def frame := OrderCNF.physicalAssignment 13 ClauseBank.typeTwo.labels.toList.toArray

private theorem alternatives {a b c d : Nat} (ab : a < b) (cd : c < d)
    (different : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (legal : ¬ ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b))) :
    (a < b ∧ b < c ∧ c < d) ∨ (c < d ∧ d < a ∧ a < b) ∨
    (a < c ∧ c < d ∧ d < b) ∨ (c < a ∧ a < b ∧ b < d) := by omega

private theorem rule0 {a b c d : Nat}
    (h : (a < b ∧ b < c ∧ c < d) ∨ (c < d ∧ d < a ∧ a < b) ∨
      (a < c ∧ c < d ∧ d < b) ∨ (c < a ∧ a < b ∧ b < d))
    (p0 : c < b) (p1 : b < d) : c < a := by omega

private theorem rule1 {a b c d : Nat}
    (h : (a < b ∧ b < c ∧ c < d) ∨ (c < d ∧ d < a ∧ a < b) ∨
      (a < c ∧ c < d ∧ d < b) ∨ (c < a ∧ a < b ∧ b < d))
    (p0 : c < a) (p1 : a < d) : b < d := by omega

private theorem rule2 {a b c d : Nat}
    (h : (a < b ∧ b < c ∧ c < d) ∨ (c < d ∧ d < a ∧ a < b) ∨
      (a < c ∧ c < d ∧ d < b) ∨ (c < a ∧ a < b ∧ b < d))
    (p0 : a < c) : a < d := by omega

private theorem rule3 {a b c d : Nat}
    (h : (a < b ∧ b < c ∧ c < d) ∨ (c < d ∧ d < a ∧ a < b) ∨
      (a < c ∧ c < d ∧ d < b) ∨ (c < a ∧ a < b ∧ b < d))
    (p0 : c < b) (p1 : a < c) : d < b := by omega

/-- Consecutive links of the three nonsingleton decreasing-rank chains.
Together with singleton columns 0 and 1 these chains cover every middle cell. -/
theorem cover (r : Cell 13 → Fin 39) (ok : ValidStack frame (fun x y => r x < r y)) :
    r (1,3) < r (1,2) ∧
    r (1,4) < r (1,3) ∧
    r (1,7) < r (1,4) ∧
    r (1,8) < r (1,7) ∧
    r (1,9) < r (1,8) ∧
    r (1,10) < r (1,5) ∧
    r (1,11) < r (1,6) ∧
    r (1,12) < r (1,11) := by
  let q (v : Cell 13) : Nat := (r v).val
  have neq (x y : Cell 13) (h : x ≠ y) : q x ≠ q y := by
    rcases ok.2.2.1 x y h with less | more
    · exact Nat.ne_of_lt less
    · exact Nat.ne_of_gt more
  have e16_15 : q (1,3) < q (1,2) := ok.2.2.2.1 (.inr (1,2))
  have e17_16 : q (1,4) < q (1,3) := ok.2.2.2.1 (.inr (1,3))
  have e20_33 : q (1,7) < q (2,7) := ok.2.2.2.1 (.inl (1,7))
  have e33_32 : q (2,7) < q (2,6) := ok.2.2.2.1 (.inr (2,6))
  have e32_31 : q (2,6) < q (2,5) := ok.2.2.2.1 (.inr (2,5))
  have e31_18 : q (2,5) < q (1,5) := ok.2.2.2.1 (.inl (1,5))
  have e32_18 : q (2,6) < q (1,5) := Nat.lt_trans e32_31 e31_18
  have e33_18 : q (2,7) < q (1,5) := Nat.lt_trans e33_32 e32_18
  have e20_18 : q (1,7) < q (1,5) := Nat.lt_trans e20_33 e33_18
  have e18_19 : q (1,5) < q (1,6) := ok.2.2.2.1 (.inr (1,5))
  have e20_17 : q (1,7) < q (1,4) := rule0 (alternatives
    (a := q (1,4)) (b := q (1,5)) (c := q (1,7)) (d := q (1,6))
    (ok.2.2.2.1 (.inr (1,4))) (ok.2.2.2.1 (.inr (1,6)))
    ⟨neq (1,4) (1,7) (by decide), neq (1,4) (1,6) (by decide), neq (1,5) (1,7) (by decide), neq (1,5) (1,6) (by decide)⟩
    (ok.2.2.2.2 (.inr (1,4)) (.inr (1,6)) rfl)) e20_18 e18_19
  have e21_20 : q (1,8) < q (1,7) := ok.2.2.2.1 (.inr (1,7))
  have e22_21 : q (1,9) < q (1,8) := ok.2.2.2.1 (.inr (1,8))
  have e34_35 : q (2,8) < q (2,9) := ok.2.2.2.1 (.inr (2,8))
  have e35_22 : q (2,9) < q (1,9) := ok.2.2.2.1 (.inl (1,9))
  have e34_22 : q (2,8) < q (1,9) := Nat.lt_trans e34_35 e35_22
  have e21_33 : q (1,8) < q (2,7) := Nat.lt_trans e21_20 e20_33
  have e22_33 : q (1,9) < q (2,7) := Nat.lt_trans e22_21 e21_33
  have e23_33 : q (1,10) < q (2,7) := rule1 (alternatives
    (a := q (1,9)) (b := q (1,10)) (c := q (2,8)) (d := q (2,7))
    (ok.2.2.2.1 (.inr (1,9))) (ok.2.2.2.1 (.inr (2,7)))
    ⟨neq (1,9) (2,8) (by decide), neq (1,9) (2,7) (by decide), neq (1,10) (2,8) (by decide), neq (1,10) (2,7) (by decide)⟩
    (ok.2.2.2.2 (.inr (1,9)) (.inr (2,7)) rfl)) e34_22 e22_33
  have e23_32 : q (1,10) < q (2,6) := rule2 (alternatives
    (a := q (1,10)) (b := q (1,11)) (c := q (2,7)) (d := q (2,6))
    (ok.2.2.2.1 (.inr (1,10))) (ok.2.2.2.1 (.inr (2,6)))
    ⟨neq (1,10) (2,7) (by decide), neq (1,10) (2,6) (by decide), neq (1,11) (2,7) (by decide), neq (1,11) (2,6) (by decide)⟩
    (ok.2.2.2.2 (.inr (1,10)) (.inr (2,6)) rfl)) e23_33
  have e23_18 : q (1,10) < q (1,5) := Nat.lt_trans e23_32 e32_18
  have e24_37 : q (1,11) < q (2,11) := ok.2.2.2.1 (.inl (1,11))
  have e37_36 : q (2,11) < q (2,10) := ok.2.2.2.1 (.inr (2,10))
  have e24_36 : q (1,11) < q (2,10) := Nat.lt_trans e24_37 e37_36
  have e35_33 : q (2,9) < q (2,7) := Nat.lt_trans e35_22 e22_33
  have e36_33 : q (2,10) < q (2,7) := rule3 (alternatives
    (a := q (2,8)) (b := q (2,7)) (c := q (2,9)) (d := q (2,10))
    (ok.2.2.2.1 (.inr (2,7))) (ok.2.2.2.1 (.inr (2,9)))
    ⟨neq (2,8) (2,9) (by decide), neq (2,8) (2,10) (by decide), neq (2,7) (2,9) (by decide), neq (2,7) (2,10) (by decide)⟩
    (ok.2.2.2.2 (.inr (2,7)) (.inr (2,9)) rfl)) e35_33 e34_35
  have e32_19 : q (2,6) < q (1,6) := ok.2.2.2.1 (.inl (1,6))
  have e33_19 : q (2,7) < q (1,6) := Nat.lt_trans e33_32 e32_19
  have e36_19 : q (2,10) < q (1,6) := Nat.lt_trans e36_33 e33_19
  have e24_19 : q (1,11) < q (1,6) := Nat.lt_trans e24_36 e36_19
  have e25_24 : q (1,12) < q (1,11) := ok.2.2.2.1 (.inr (1,11))
  exact ⟨e16_15, e17_16, e20_17, e21_20, e22_21, e23_18, e24_19, e25_24⟩

private def color (x : Fin 13) : Fin 5 :=
  (#[0,1,2,2,2,3,4,2,2,2,3,4,4] : Array (Fin 5))[x.val]!

private def pairs : List (Fin 13 × Fin 13) :=
  [(2,3),(2,4),(2,7),(2,8),(2,9),(3,4),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(7,8),(7,9),(8,9),(5,10),(6,11),(6,12),(11,12)]

private theorem same_pair :
    ∀ x y : Fin 13, x < y → color x = color y → (x,y) ∈ pairs := by decide

private theorem consumes {α : Type} (label : α → Fin 5) (xs : List α) (available : List (Fin 5))
    (unique : xs.Pairwise (fun x y => label x ≠ label y))
    (inside : ∀ x ∈ xs, label x ∈ available) : xs.length ≤ available.length := by
  induction xs generalizing available with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨distinct,tail⟩ := List.pairwise_cons.mp unique
    have hx := inside x (by simp)
    have sub := ih (available.erase (label x)) tail (by
      intro y hy
      apply (List.mem_erase_of_ne (Ne.symm (distinct y hy))).mpr
      exact inside y (by simp [hy]))
    have len := List.length_erase_of_mem hx
    have nz : available.length ≠ 0 := by
      cases available <;> simp_all
    simp only [List.length_cons]
    omega

def Increasing (r : Cell 13 → Fin 39) (xs : List (Fin 13)) :=
  xs.Pairwise fun x y => x < y ∧ r (1,x) < r (1,y)

theorem upper (r : Cell 13 → Fin 39) (ok : ValidStack frame (fun x y => r x < r y))
    (xs : List (Fin 13)) (inc : Increasing r xs) : xs.length ≤ 5 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := cover r ok
  apply consumes color xs (List.finRange 5)
  · apply List.Pairwise.imp _ inc
    intro x y h eq
    have member := same_pair x y h.1 eq
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := member <;> obtain ⟨_,lt⟩ := h <;> omega
  · intro x _
    exact List.mem_ofFn.mpr ⟨color x,rfl⟩

private def exampleRank (v : Cell 13) : Fin 39 :=
  (#[0,5,34,31,32,33,6,9,10,11,24,23,12,2,3,36,19,18,37,38,17,16,15,20,21,14,1,4,35,26,27,30,29,28,7,8,25,22,13] : Array (Fin 39))[13*v.1.val+v.2.val]!

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sharp : ∃ r : Cell 13 → Fin 39, ValidStack frame (fun x y => r x < r y) ∧
    ∃ xs, Increasing r xs ∧ xs.length = 5 := by
  exact ⟨exampleRank,(check_iff _ _).mp (by decide),[0,1,2,5,6],by unfold Increasing; decide,rfl⟩

end MapFolding.MiddleSubsequence
