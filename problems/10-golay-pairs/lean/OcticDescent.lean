import BlockFilterNorm
import OcticLanguage

namespace OcticLanguage
open QuarticBlock FilterLanguage BlockFilterCore Golay

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allGram : octicCodes.all (gramCheck 26)=true := by decide

theorem octicGram (c : Code) (hc : c ∈ octicCodes) : unitGram 26 26 c.u c.v :=
  checked_gram 26 (by decide) c (List.all_eq_true.mp allGram _ hc)

/-- At either signed root and any of the four certified F13 filters,
an actual binary Golay pair satisfying AW*−lambda BW = 0 mod 13 has
length 26m, where a binary Golay pair of length m exists. -/
theorem octic_modular_descent (n : Nat) (c : Code) (hc : c ∈ octicCodes) (x y : Row)
    (hx : binary n x) (hy : binary n y) (h : complementary n x y)
    (filterEq : equation ⟨26,8,13,c⟩ n x y) :
    ∃ m, n=m*26 ∧ ∃ e f, binary m e ∧ binary m f ∧ complementary m e f := by
  obtain ⟨ow,shape⟩ := octic_blocks c hc n x y hx hy filterEq
  exact descend ⟨26,8,13,c⟩ (show 0 < 26 by decide) n x y hx hy h (octicGram c hc) ow shape

/-- The converse norm calculation applies to every pair of outer integer rows. -/
theorem octic_complementary_iff (m : Nat) (c : Code) (hc : c ∈ octicCodes) (e f : Row) :
    let out := expand 26 c.u c.v e f
    complementary (m*26) (fun j=>(out j).1) (fun j=>(out j).2) ↔ complementary m e f :=
  complementary_iff m 26 (by decide) 26 (by decide) c.u c.v e f (octicGram c hc)

#print axioms octic_modular_descent
#print axioms octic_complementary_iff
end OcticLanguage
