import PaperLayout
import SupportPeak

/-! Every integral instance in the A10-on-A0 fitting class.
Five tests suffice to identify the class. After an integral change of
basis the possible wall lengths form two independent intervals. -/

namespace PalletLoading.Paper
open AxisChange Support

variable {A B u v : ℕ}

/-- The two extremal directions are (10,7) and (17,12). The first
four comparisons bound every admitted pair in these directions. The
other four exclude every pair outside either original fitting set. -/
private theorem directions :
    FitsInto 1189 37 26 321 10 7 ∧ FitsInto 1189 37 26 548 17 12 ∧
    FitsInto 841 37 26 227 10 7 ∧ FitsInto 841 37 26 387 17 12 ∧
    FitsInto 320 10 7 1189 37 26 ∧ FitsInto 547 17 12 1189 37 26 ∧
    FitsInto 226 10 7 841 37 26 ∧ FitsInto 387 17 12 841 37 26 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    apply (wall_le_iff (by decide) (by decide)).mp <;> decide

/-- Of the five sums, three characterize the longer wall and two
characterize the shorter one. No bounds on the new dimensions are assumed. -/
theorem five_iff :
    SameProfiles 1189 841 37 26 A B u v ↔
    4*u+40*v≤A ∧ 23*u+13*v≤A ∧ A<16*u+23*v ∧
    15*u+11*v≤B ∧ B<8*u+21*v := by
  constructor
  · intro h
    exact ⟨(h.1 4 40).mp (by decide),(h.1 23 13).mp (by decide),
      lt_of_not_ge (fun t => absurd ((h.1 16 23).mpr t) (by decide)),
      (h.2 15 11).mp (by decide),
      lt_of_not_ge (fun t => absurd ((h.2 8 21).mpr t) (by decide))⟩
  rintro ⟨low,low',high,short,short'⟩
  let x := 12*u-17*v
  let y := 10*v-7*u
  have hu : u=10*x+17*y := by omega
  have hv : v=7*x+12*y := by omega
  have cost (i j : ℕ) : i*u+j*v=(i*10+j*7)*x+(i*17+j*12)*y := by
    rw [hu,hv]
    ring
  have dominates (i j p q : ℕ) (f : i*10+j*7≤p*10+q*7)
      (g : i*17+j*12≤p*17+q*12) : i*u+j*v≤p*u+q*v := by
    rw [cost i j,cost p q]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ f) (Nat.mul_le_mul_right _ g)
  obtain ⟨w₁,w₂,h₁,h₂,r₁,r₂,s₁,s₂⟩ := directions
  constructor
  · intro i j
    constructor
    · intro fit
      have f := w₁ i j fit
      have g := w₂ i j fit
      rcases (show i*10+j*7≤320 ∨ i*17+j*12≤547 by omega) with z|z
      · exact (dominates i j 4 40 z g).trans low
      · exact (dominates i j 23 13 f z).trans low'
    · intro fit
      by_contra bad
      have e := r₁ i j
      have f := r₂ i j
      have h := dominates 16 23 i j (by omega) (by omega)
      omega
  · intro i j
    constructor
    · intro fit
      exact (dominates i j 15 11 (h₁ i j fit) (h₂ i j fit)).trans short
    · intro fit
      by_contra bad
      have e := s₁ i j
      have f := s₂ i j
      have h := dominates 8 21 i j (by omega) (by omega)
      omega

/-- For every positive x,y the deficits p and q can be chosen
independently. The longer wall has min(x,y) choices and the shorter
wall has y choices. -/
theorem parameters :
    SameProfiles 1189 841 37 26 A B u v ↔
    ∃ x y p q : ℕ, 1≤p ∧ p≤min x y ∧ 1≤q ∧ q≤y ∧
      u=10*x+17*y ∧ v=7*x+12*y ∧
      A+p=321*x+548*y ∧ B+q=227*x+388*y := by
  constructor
  · intro h
    have f := five_iff.mp h
    obtain ⟨x,y,hx,hy,hu,hv⟩ := basis h
    exact ⟨x,y,16*u+23*v-A,8*u+21*v-B,by omega⟩
  · rintro ⟨x,y,p,q,parts⟩
    apply five_iff.mpr
    omega

/-- Equality in any one coordinate forces equality in all four. -/
theorem unique_minimum (h : SameProfiles 1189 841 37 26 A B u v)
    (hit : A=868 ∨ B=614 ∨ u=27 ∨ v=19) :
    A=868 ∧ B=614 ∧ u=27 ∧ v=19 := by
  obtain ⟨x,y,p,q,parts⟩ := parameters.mp h
  omega

theorem count_of_five (h : 4*u+40*v≤A ∧ 23*u+13*v≤A ∧ A<16*u+23*v ∧
    15*u+11*v≤B ∧ B<8*u+21*v) (n : ℕ) : RealPacks A B u v n ↔ n≤1038 :=
  all_equivalent (five_iff.mpr h) n

#print axioms five_iff
#print axioms parameters
#print axioms unique_minimum
#print axioms count_of_five
end PalletLoading.Paper
