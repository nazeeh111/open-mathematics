import PowerEquation

/-!
Group the multipliers of each row on the high-weight coordinates.
A block specifies the side, the relation number, and the monomials
multiplying it on the other side. The checker converts a successful
block calculation to an ordinary equation accepted by `ready`.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

structure Multipliers where
  side : Bool
  number : Nat
  factors : Row

abbrev Groups := List Multipliers

namespace Groups

def terms (b : Bool) (n : Nat) : Row → Equation → Equation
  | [], t => t
  | m :: l, t => ⟨b,n,m⟩ :: terms b n l t

def expand : Groups → Equation
  | [] => []
  | ⟨b,n,l⟩ :: g => terms b n l (expand g)

def bounded (r : Basis) : Groups → Bool
  | [] => true
  | ⟨_,n,l⟩ :: g => degree (r n) + degree l ≤ 10 && bounded r g

def multiply (a : Cols) (seed : Nat) : Row → Nat
  | [] => 0
  | m :: l => times a m seed ^^^ multiply a seed l

def result (a : Two → Nat) (r : Basis) : Groups → Nat
  | [] => 0
  | ⟨b,n,l⟩ :: g =>
    multiply (project a (!b)) (packed (project a b) (r n)) l ^^^ result a r g

theorem terms_fit (r : Basis) (b : Bool) (n : Nat) (l : Row) (s : Equation)
    (h : degree (r n) + degree l ≤ 10) (hs : s.all (fits r) = true) :
    (terms b n l s).all (fits r) = true := by
  induction l with
  | nil => exact hs
  | cons m l ih =>
    rw [degree] at h
    rw [terms,List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih (by omega)⟩
    exact decide_eq_true (show degree (r n) + deg m ≤ 10 by omega)

theorem expand_fit (r : Basis) (g : Groups) (h : bounded r g = true) :
    (expand g).all (fits r) = true := by
  induction g with
  | nil => rfl
  | cons u g ih =>
    obtain ⟨b,n,l⟩ := u
    rw [bounded,Bool.and_eq_true] at h
    exact terms_fit r b n l _ (of_decide_eq_true h.1) (ih h.2)

theorem batch_terms (a : Two → Nat) (r : Basis) (b : Bool)
    (n : Nat) (l : Row) (s : Equation) :
    batch a r (terms b n l s) =
      multiply (project a (!b)) (packed (project a b) (r n)) l ^^^ batch a r s := by
  induction l with
  | nil => simp [terms,multiply]
  | cons m l ih =>
    rw [terms,batch,multiply,ih,Nat.xor_assoc]
    rfl

theorem batch_expand (a : Two → Nat) (r : Basis) (g : Groups) :
    batch a r (expand g) = result a r g := by
  induction g with
  | nil => rfl
  | cons u g ih =>
    obtain ⟨b,n,l⟩ := u
    rw [expand,result,batch_terms,ih]

def test (i : Index) (g : Groups) : Bool :=
  bounded rows g && result binary rows g == binarySquare i

theorem sound (i : Index) (g : Groups) (ok : test i g = true) :
    ∃ s, ready binary binarySquare rows i s = true := by
  rw [test,Bool.and_eq_true] at ok
  refine ⟨expand g,?_⟩
  rw [ready,Bool.and_eq_true,batch_expand]
  exact ⟨expand_fit _ _ ok.1,ok.2⟩

/- This reader supplies data only. Even arbitrary choices of blocks
must pass the degree check and the equality on the entire grid. -/
open Lean in
elab "powerGroups%" i:num : term => do
  let v := cells 52 id (pairCode i.getNat)
  let mut bins : Array (List Nat) := Array.replicate 4096 []
  for x in v do
    bins := bins.modify (x % 4096) fun l => (x >>> 12) :: l
  let mut all := []
  for j in [:bins.size] do
    let l := bins[j]!
    unless l.isEmpty do
      let b := j % 2 == 1
      let v := l.foldl (fun a z => (a <<< 40) + z) 0
      let ms := mkApp (mkConst ``readRow) (mkRawNatLit ((v <<< 16) + l.length))
      all := mkApp3 (mkConst ``Multipliers.mk) (toExpr b) (mkRawNatLit (j/2)) ms :: all
  Meta.mkListLit (mkConst ``Multipliers) all

end Groups

def Certified (n : Nat) := ∀ h : n < 268, ∃ s,
  ready binary binarySquare rows ⟨n,h⟩ s = true

theorem certified_of_groups (n : Nat) (h : n < 268) (g : Groups)
    (ok : Groups.test ⟨n,h⟩ g = true) : Certified n :=
  fun _ => Groups.sound ⟨n,h⟩ g ok

#print axioms certified_of_groups

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
