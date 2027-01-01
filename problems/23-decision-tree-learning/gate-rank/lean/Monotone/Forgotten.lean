import Monotone.PriceScan

/-! If no pure part is confirmed, the trigger can be assigned zero
in the comparison. This changes no row still able to succeed. -/
namespace CubeTree.Forgotten
open Finset
variable {I J : Type} [DecidableEq I]

/-- Z consists of pins to zero. Y consists of confirmed ones. -/
def wins (R : J → Finset I) (A : Finset J) (Z Y : Finset I) (x : I → Bool) :=
  ∃ j ∈ A, (∀ i ∈ R j, i ∉ Z) ∧ (∀ i ∈ R j, i ∈ Y ∨ x i = true)

omit [DecidableEq I] in
theorem actual (R : J → Finset I) (A : Finset J)
    (Z Y : Finset I) (x : I → Bool)
    (zero : ∀ i ∈ Z, x i = false) (one : ∀ i ∈ Y, x i = true) :
    wins R A Z Y x ↔ ∃ j ∈ A, ∀ i ∈ R j, x i = true := by
  constructor
  · rintro ⟨j,m,_,all⟩
    exact ⟨j,m,fun i hi => (all i hi).elim (one i) id⟩
  rintro ⟨j,m,all⟩
  refine ⟨j,m,fun i hi z => ?_, fun i hi => Or.inr (all i hi)⟩
  have eq := zero i z
  rw [all i hi] at eq
  contradiction

theorem killed (R : J → Finset I) (A : Finset J) (i : I)
    (Z Y : Finset I) (x : I → Bool)
    (hit : ∀ j ∈ A, i ∈ R j → ∃ k ∈ R j, k ∈ Z) :
    wins R A Z (insert i Y) x ↔ wins R A (insert i Z) Y x := by
  constructor
  · rintro ⟨j,m,alive,all⟩
    have missing : i ∉ R j := by
      intro h
      obtain ⟨k,hk,z⟩ := hit j m h
      exact alive k hk z
    refine ⟨j,m,?_,?_⟩
    · intro k hk z
      rcases mem_insert.mp z with e|z'
      · exact missing (e ▸ hk)
      exact alive k hk z'
    intro k hk
    rcases all k hk with y|t
    · rcases mem_insert.mp y with e|z
      · exact False.elim (missing (e ▸ hk))
      exact Or.inl z
    exact Or.inr t
  rintro ⟨j,m,a,b⟩
  exact ⟨j,m,fun k hk z => a k hk (mem_insert_of_mem z),
    fun k hk => (b k hk).imp_left mem_insert_of_mem⟩

/-- Only positive replies in confirmed rows need to be kept. A row
that was confirmed earlier can be killed by a later ordinary answer. -/
theorem survivesDeath (P : J → Finset I) (confirmed dead : Finset J)
    (j : J) (i : I) (y : j ∈ confirmed) (_z : j ∈ dead) (inside : i ∈ P j) :
    i ∈ confirmed.biUnion P :=
  mem_biUnion.mpr ⟨j,y,inside⟩

/-- Credit uses the set of all tested names in a prefix, not the number
first tested when the witness was used. -/
theorem witnesses (moves : Finset J) (tested : Finset I) (first : J → I)
    (seen : ∀ a ∈ moves, first a ∈ tested) (inj : Set.InjOn first moves) :
    moves.card ≤ tested.card := by
  have h : moves.image first ⊆ tested := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact seen a ha
  simpa [card_image_iff.mpr inj] using card_le_card h

theorem many (A : Finset J) (P : J → Finset I) (U : Finset I) (D M : ℕ)
    (inside : ∀ v ∈ A, P v ⊆ U) (large : ∀ v ∈ A, M ≤ (P v).card)
    (cap : ∀ i ∈ U, (A.filter fun v => i ∈ P v).card ≤ D) :
    A.card*M ≤ U.card*D := by
  calc
    _ = ∑ _v ∈ A, M := by simp
    _ ≤ ∑ v ∈ A, (P v).card := sum_le_sum large
    _ = ∑ v ∈ A, ∑ i ∈ U, if i ∈ P v then 1 else 0 := by
      apply sum_congr rfl
      intro v hv
      have eq : U.filter (fun i => i ∈ P v) = P v := by
        ext i
        simp only [mem_filter,and_iff_right_iff_imp]
        exact fun hii => inside v hv hii
      rw [← sum_filter,eq]
      simp
    _ = ∑ i ∈ U, ∑ v ∈ A, if i ∈ P v then 1 else 0 := sum_comm
    _ ≤ ∑ _i ∈ U, D := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      simpa using cap i hi
    _ = _ := by simp

/-- Twice the mistake charge, without truncating subtraction. -/
theorem credit (D B Jc U flags errors : ℕ) (pos : 1 ≤ D)
    (paid : B*(32*(D+1)^2) ≤ U*D) (fresh : Jc ≤ U)
    (count : errors ≤ (D+1)*flags + D*B) :
    8*errors + Jc ≤ 2*U + 8*(D+1)*flags := by
  have b : 8*D*B ≤ U := by
    apply le_of_mul_le_mul_right _ (show 0 < D by omega)
    nlinarith [Nat.zero_le (D*D*B),Nat.zero_le (D*B),Nat.zero_le B]
  linarith

end CubeTree.Forgotten
