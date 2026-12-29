import Top
import Temporary
import Indexed
import DualCount

/-!
# From a detected top form to a choice of labelled copies

Unused labels span only at the central step. After replacing the extra
copy we require only a nonzero coefficient. Zero vectors are left out of
the cohomology calculation but the final selection uses the original indices.
-/

noncomputable section
namespace AJT.Graded
open MvPolynomial
open scoped Classical

local instance selectedPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem selected {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (E : J → Fin (n+1) → ZMod 5)
    (hd : ∀ U : Submodule (ZMod 5) (Fin (n+1) → ZMod 5),
      2 * (n+1 - Module.finrank (ZMod 5) U) ≤ AJT.DualCount.outside E U + 1 ∧
      (U ≠ ⊤ → 2 ≤ AJT.DualCount.outside E U))
    (hp : ∀ U : Submodule (ZMod 5) (Fin n → ZMod 5),
      2 * (n - Module.finrank (ZMod 5) U) ≤
        (Finset.univ.filter (fun i => (fun j : Fin n => E i j.castSucc) ∉ U)).card) :
    ∃ t : Finset (J × Fin 3), coeff (AJT.WangYang.fours (Fin (n+1)))
      (∏ i ∈ t, AJT.WangYang.lin (E i.1)) ≠ 0 := by
  have bound : ak (asList E) ≤ 1 := by
    rw [c2]
    intro U
    rw [z_asList, add_comm 1]
    exact (hd U).1
  have misses : ∀ H : Submodule (ZMod 5) (Fin (n+1) → ZMod 5),
      Module.finrank (ZMod 5) H + 1 = n+1 → 2 ≤ z (asList E) H := by
    intro H hH
    rw [z_asList]
    apply (hd H).2
    intro h
    rw [h, finrank_top, Module.finrank_fin_fun] at hH
    omega
  have proj : ak (((asList E).map (S n)).filter (fun w => decide (w ≠ 0))) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [c2]
    intro U
    rw [z_projection, zero_add]
    exact hp U
  obtain ⟨P, hP, hc⟩ := central_one (asList E) (asList_ne E) bound misses proj
  obtain ⟨s, hs, _, h⟩ := removeTemporary (asList E) (Pi.single (Fin.last n) 1) P hP hc
  exact indexed E s hs h

#print axioms selected
end AJT.Graded
end
