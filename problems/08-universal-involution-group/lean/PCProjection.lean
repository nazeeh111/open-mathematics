import PCColumns
import PCNecessary

/-!
Projecting the actual ordered commutators. A missing column may suppress
a discrepancy only when the defining bracket is exact, or when the
weight argument proves that the two images commute.
-/

namespace UniversalInvolutionGroup.PC.Certificate

open ColourDescent

def discrepancy (a : Ix × Ix) : G4 :=
  let j := a.1
  let i := a.2
  if i < j then U.mul (U.inv (repr U basis (table.tail j i))) (U.comm (basis j) (basis i))
  else U.one

theorem discrepancy_eq {i j : Ix} (ij : i < j) :
    U.comm (basis j) (basis i) =
      U.mul (repr U basis (table.tail j i)) (discrepancy (j,i)) := by
  simp only [discrepancy,ij,↓reduceIte]
  rw [← U.assoc, U.mulInv, U.oneMul]

theorem definition_exact (k : Ix) (hk : 4 ≤ k.val) :
    discrepancy (left k,right k) = U.one := by
  have d := parents k hk
  simp only [discrepancy,d.2.2.1,↓reduceIte,d.2.2.2.2.2]
  rw [repr_single, ← basis_bracket k hk, U.invMul]

variable {A : Type} {G : GroupLaws A} (f : U.Surjection G)
local infixr:70 " * " => G.mul

def Projected := ∀ a, G.Central (f.π (discrepancy a))

def onError (r : Nat) :=
  if r < size then f.π (discrepancy (errorPair r)) else G.one

def morphism : Hom U G := ⟨f.π,f.one,f.mul⟩

theorem projected_equation {i j : Ix} (ij : i < j) :
    G.comm (images f j) (images f i) =
      repr G (images f) (table.tail j i) * f.π (discrepancy (j,i)) := by
  have e : f.π (repr U basis (table.tail j i)) = repr G (images f) (table.tail j i) :=
    (morphism f).on_eval (fun _ _ => rfl)
  unfold images
  rw [← f.comm,discrepancy_eq ij,f.mul,e]
  rfl

theorem projected_symmetric (i j : Ix) :
    G.comm (images f i) (images f j) = G.comm (images f j) (images f i) := by
  unfold images
  rw [← f.comm,← f.comm,M.sq_symm (basis_sq i) (basis_sq j)]

theorem projected_rules (h : Projected f) : CentralRules G (images f) table.weight := by
  have side (j i : Ix) (lt : i < j) :
      ∃ (l : List Ix) (z : A), (∀ k ∈ l, table.weight j + table.weight i ≤ table.weight k) ∧
        G.Central z ∧ G.comm (images f j) (images f i) = eval G (images f) l * z :=
    ⟨word 268 (table.tail j i),_,fun k hk => (table_graded j i lt k hk).2,
      h _,projected_equation f lt⟩
  intro j i
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|lt
  · exact side j i lt
  · rw [Fin.ext eq]
    exact ⟨[],G.one,by simp,G.center_one,(G.comm_eq_one_iff.mpr rfl).trans (G.oneMul _).symm⟩
  · obtain ⟨l,z,p,q,r⟩ := side i j lt
    refine ⟨l,z,?_,q,(projected_symmetric f j i).trans r⟩
    intro k hk
    rw [Nat.add_comm]
    exact p k hk

theorem projected_parents : Parentage G (images f) table.weight := by
  intro j hj
  obtain ⟨p,q,wt,e⟩ := basis_parents j hj
  exact ⟨p,q,wt,(f.comm _ _).symm.trans (congrArg f.π e)⟩

theorem projected_high (h : Projected f) (j i : Ix)
    (heavy : 11 < table.weight j + table.weight i) :
    G.Commutes (images f j) (images f i) :=
  high_commutes G (c:=10) (fun k => ⟨(table_bounds k).1,(table_bounds k).2.1⟩)
    (fun u => f.sq (basis_sq u)) (projected_parents f) (projected_rules f h) j i heavy

theorem projected_zero (numbering : Numbering) (h : Projected f) {j i : Ix} (ij : i < j)
    (zero : column j.val i.val = 0) : f.π (discrepancy (j,i)) = G.one := by
  rcases zero_case numbering ij zero with high|⟨k,hk,rfl,rfl⟩
  · have big : 11 < table.weight j + table.weight i := by omega
    have a := projected_equation f ij
    rwa [G.comm_eq_one_iff.mpr (projected_high f h j i big),
      table_empty_nat ij (by omega),repr_zero, G.oneMul,eq_comm] at a
  · rw [definition_exact k hk,f.one]

theorem indexed_discrepancy (numbering : Numbering) {i j : Ix} (ij : i < j)
    (nonzero : column j.val i.val ≠ 0) :
    onError f (column j.val i.val - 1) = f.π (discrepancy (j,i)) := by
  obtain ⟨h,e⟩ := address_ok numbering ij nonzero
  rw [onError,if_pos h,e]

theorem indexed_rules (numbering : Numbering) (h : Projected f) (m : Nat) (L : G.Linear)
    (unit : ∀ r, L.φ (2^r) = G.iterateSquare m (onError f r)) :
    Rules G (images f) 0 m L delta := by
  refine ⟨fun k _ => f.sq (basis_sq k), ?_, ?_, ?_⟩
  · intro j i hj hi
    have a := (table_cut j (by decide : 6 ≤ 20)).mp (show 60 ≤ j.val from hj)
    have b := (table_cut i (by decide : 6 ≤ 20)).mp (show 60 ≤ i.val from hi)
    exact projected_high f h _ _ (by omega)
  · intro j i _ _ high
    exact projected_high f h _ _ (by omega)
  · intro j i _ ij
    refine ⟨f.π (discrepancy (j,i)), h _, ?_, projected_equation f ij⟩
    rw [delta]
    split
    · rename_i z
      rw [projected_zero f numbering h ij z,G.iter_zero,L.zero]
    · rename_i nz
      rw [unit,indexed_discrepancy f numbering ij nz]

end UniversalInvolutionGroup.PC.Certificate
