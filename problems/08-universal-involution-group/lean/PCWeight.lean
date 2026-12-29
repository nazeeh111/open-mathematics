import PCSpec
import HyperRules
import CentralLift

/-!
Weight pruning in a central extension. When the interchange rules
are correct modulo the centre, a pair of total weight greater than
the class cutoff plus one already commutes exactly. This proof only
uses Hall–Witt, a positive weight, and bracket parentage.
-/

namespace UniversalInvolutionGroup.PC

variable {n : Nat} (G : GroupLaws A)

theorem eval_commutes (g : Fin n → A) (x : A) (l : List (Fin n))
    (h : ∀ j ∈ l, G.Commutes x (g j)) : G.Commutes x (eval G g l) := by
  induction l with
  | nil => exact (G.mulOne x).trans (G.oneMul x).symm
  | cons j l ih =>
    exact G.commutes_mul (h j List.mem_cons_self) (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem cycle {x y z : A} (hx : square G.mul x = G.one) (hy : square G.mul y = G.one)
    (hz : square G.mul z = G.one)
    (hxy : G.Commutes (G.comm x y) z) (hyz : G.Commutes (G.comm y z) x) :
    G.Commutes (G.comm z x) y := by
  have h := G.hall_witt x y z
  rw [G.inverse_unique (x := x) (y := x) hx, G.inverse_unique (x := y) (y := y) hy,
    G.inverse_unique (x := z) (y := z) hz, G.comm_eq_one_iff.mpr hxy,
    G.comm_eq_one_iff.mpr hyz, G.conj_one, G.conj_one, G.oneMul, G.oneMul] at h
  have h' := congrArg (fun t => G.conj t (G.inv x)) h
  simp only [G.conj_comp, G.mulInv,
    G.conjugate_fixed ((G.mulOne _).trans (G.oneMul _).symm), G.conj_one] at h'
  exact G.comm_eq_one_iff.mp h'

def Parentage (g : Fin n → A) (w : Fin n → Nat) : Prop :=
  ∀ j, 1 < w j → ∃ p q, w p + w q = w j ∧ G.comm (g p) (g q) = g j

def CentralRules (g : Fin n → A) (w : Fin n → Nat) : Prop :=
  ∀ i j, ∃ (l : List (Fin n)) (z : A),
    (∀ k ∈ l, w i + w j ≤ w k) ∧ G.Central z ∧
    G.comm (g i) (g j) = G.mul (eval G g l) z

theorem high_commutes {g : Fin n → A} {w : Fin n → Nat} {c : Nat}
    (bounds : ∀ i, 1 ≤ w i ∧ w i ≤ c) (sq : ∀ i, square G.mul (g i) = G.one)
    (parent : Parentage G g w) (rules : CentralRules G g w)
    (i j : Fin n) (heavy : c + 1 < w i + w j) : G.Commutes (g i) (g j) := by
  have aux (m : Nat) (j : Fin n) (le : w j ≤ m) (i : Fin n) (h : c + 1 < w i + w j) :
      G.Commutes (g i) (g j) := by
    induction m generalizing i j with
    | zero => have := bounds j; omega
    | succ m ih =>
      have hj : 1 < w j := by have := bounds i; omega
      obtain ⟨p,q,hwt,eq⟩ := parent j hj
      have hp := bounds p
      have hq := bounds q
      have side (x y u : Fin n) (lt : w u ≤ m) (large : c + 1 < w x + w y + w u) :
          G.Commutes (G.comm (g x) (g y)) (g u) := by
        obtain ⟨l,z,hk,hz,e⟩ := rules x y
        rw [e]
        apply Eq.symm
        apply G.commutes_mul _ (hz _).symm
        apply eval_commutes
        intro k mem
        exact (ih u lt k (by have := hk k mem; omega)).symm
      rw [← eq]
      exact (cycle G (sq q) (sq i) (sq p) (side q i p (by omega) (by omega))
        (side i p q (by omega) (by omega))).symm
  exact aux _ j (Nat.le_refl _) i heavy

end UniversalInvolutionGroup.PC
