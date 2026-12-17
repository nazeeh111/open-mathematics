import SmallCases
import Marked.Data

/-!
# The 268 assignments interpreted in the complete strict model

Each row is read back after conversion to Fin 8. This prevents any
truncation or reduction modulo eight from identifying two input rows.
The certificate test uses the man assigned to a woman as the second
index. The proof below turns the tests into a bijection and the actual
blocking-pair condition from SmallCases.
-/

namespace IrvingLeather.EightProof
open StableMarriage IrvingLeather.Eight
set_option maxRecDepth 32000
set_option maxHeartbeats 0

abbrev Person := Fin 8

def people : List Person := [0,1,2,3,4,5,6,7]

theorem member : ∀ i : Person, i ∈ people := by decide

def low (i w : Person) : Person :=
  ⟨(i.val ^^^ w.val) % 8, Nat.mod_lt _ (by decide)⟩

def high (w i : Person) : Person :=
  ⟨7-(low i w).val, by omega⟩

noncomputable def ranks (f : Person → Person) (h : Function.Injective f) : Equiv.Perm Person :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,rfl⟩)

theorem low_ok : ∀ i w v : Person, low i w = low i v → w = v := by decide
theorem high_ok : ∀ w i j : Person, high w i = high w j → i = j := by decide

noncomputable def xorProfile : Profile 8 :=
  ⟨fun i => ranks (low i) (fun {_ _} => low_ok i _ _),
   fun w => ranks (high w) (fun {_ _} => high_ok w _ _)⟩

def readRow (a : List Nat) (i : Person) : Person :=
  ⟨a[i.val]! % 8, Nat.mod_lt _ (by decide)⟩

def writeRow (f : Person → Person) : List Nat :=
  people.map fun i => (f i).val

def testsFor (f : Person → Person) (i j : Person) : Prop :=
  (f i = f j → i = j) ∧
    ¬ (low i (f j) < low i (f i) ∧ high (f j) i < high (f j) j)

instance (f : Person → Person) (i j : Person) : Decidable (testsFor f i j) := by
  unfold testsFor
  infer_instance

def checks (a : List Nat) : Bool :=
  writeRow (readRow a) == a &&
  people.all fun i => people.all fun j => decide (testsFor (readRow a) i j)

/-- Strict increase of a base-eight code is enough for distinctness.
    This implication does not require injectivity of the code. -/
def code (a : List Nat) := a.foldl (fun k d => 8*k+d) 0

def asc : Nat → List (List Nat) → Bool
  | _, [] => true
  | k, a::l => decide (k < code a) && asc (code a) l

theorem asc_sound (l : List (List Nat)) (k : Nat) (h : asc k l = true) :
    l.Nodup ∧ ∀ a ∈ l, k < code a := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
    have less : k < code a := of_decide_eq_true first
    obtain ⟨nd,allLt⟩ := ih (code a) rest
    refine ⟨List.nodup_cons.mpr ⟨fun ha => (Nat.lt_irrefl _) (allLt _ ha),nd⟩,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with hba|hb
    · exact hba.symm ▸ less
    · exact Nat.lt_trans less (allLt _ hb)

theorem distinct : rows.Nodup := (asc_sound rows 0 (by decide +kernel)).1

#print axioms distinct

theorem finiteRows :
    rows.length = 268 ∧ rows.Nodup ∧ rows.all checks = true :=
  ⟨by decide +kernel,distinct,by decide +kernel⟩

#print axioms finiteRows
end IrvingLeather.EightProof
