import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OwnerMeridians
open scoped BigOperators

/-- Meridian coordinates p=(0,0), q=(1,0), s=(a,b), t=(c,d).
The assumptions say that s,t are above pq and that the turns at s and t
along the boundary p,s,t,q are strictly clockwise. The conclusion gives
an interior point common to the chords pt and qs. -/
theorem crossing {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (turn_s : a*d < b*c) (turn_t : b*(1-c) < d*(1-a)) :
    ∃ u v : ℝ, 0<u ∧ u<1 ∧ 0<v ∧ v<1 ∧ u*c = (1-v)+v*a ∧ u*d = v*b := by
  let H := b*c + d*(1-a)
  have Hb : b < H := by dsimp [H]; linarith
  have Hd : d < H := by dsimp [H]; linarith
  have pos := lt_trans hb Hb
  refine ⟨b/H,d/H,div_pos hb pos,(div_lt_one pos).mpr Hb,
    div_pos hd pos,(div_lt_one pos).mpr Hd,?_,?_⟩
  · field_simp [pos.ne']; dsimp [H]; ring
  · field_simp; ring

/-- Lifting a chord-interior point to the original triangle: an interior
point s of edge ab and a point strictly between the apex and s give three
strictly positive barycentric coordinates. -/
theorem lift_chord {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p a b : E) {t r : ℝ} (ht : 0<t) (ht' : t<1) (hr : 0<r) (hr' : r<1) :
    ∃ u v w : ℝ, 0<u ∧ 0<v ∧ 0<w ∧ u+v+w=1 ∧
      (1-t) • p + t • ((1-r) • a + r • b) = u • p + v • a + w • b := by
  exact ⟨1-t,t*(1-r),t*r,sub_pos.mpr ht',mul_pos ht (sub_pos.mpr hr'),
    mul_pos ht hr,by ring,by rw [smul_add,smul_smul,smul_smul,add_assoc]⟩

/-- After cutting the direction circle at an arc endpoint, positive arcs
are represented by disjoint open intervals. Endpoints may coincide. -/
theorem interval_budget {ι : Type*} (S : Finset ι) (left right : ι → ℝ)
    (L R : ℝ) (hLR : L ≤ R)
    (bounds : ∀ i ∈ S, L ≤ left i ∧ left i < right i ∧ right i ≤ R)
    (separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → right i ≤ left j ∨ right j ≤ left i) :
    ∑ i ∈ S, (right i-left i) ≤ R-L := by
  classical
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S left hS
      have hi' := bounds i hi
      have ht := ih (S.erase i) (Finset.erase_ssubset hi) (right i) hi'.2.2
        (fun j hj => by
          obtain ⟨hne,hjS⟩ := Finset.mem_erase.mp hj
          have hj' := bounds j hjS
          refine ⟨?_,hj'.2⟩
          rcases separate i hi j hjS hne.symm with h|h
          · exact h
          · exact False.elim ((not_lt_of_ge (h.trans (hmin j hjS))) hj'.2.1))
        (fun j hj k hk hne => separate j (Finset.mem_of_mem_erase hj) k
          (Finset.mem_of_mem_erase hk) hne)
      have eq := Finset.sum_erase_add S (fun j => right j-left j) hi
      rw [← eq]
      dsimp only
      linarith only [ht,hi'.1]
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [hempty,hLR]

/-- A finite owner class with at most B narrow transitions. The width budget
is applied only to the other transitions. -/
theorem exception_budget {ι : Type*} (S : Finset ι) (narrow : ι → Prop)
    [DecidablePred narrow] (w : ι → ℝ) (B : Nat) (T δ : ℝ) (hδ : 0<δ)
    (few : (S.filter narrow).card ≤ B)
    (wide : ∀ i ∈ S, ¬narrow i → δ ≤ w i)
    (budget : ∑ i ∈ S.filter (fun i => ¬narrow i), w i ≤ T) :
    S.card ≤ B + ⌊T/δ⌋₊ := by
  let G := S.filter (fun i => ¬narrow i)
  have lower : ∑ _i ∈ G, δ ≤ ∑ i ∈ G, w i := by
    apply Finset.sum_le_sum
    intro i hi
    exact wide i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have bound : (G.card : ℝ)*δ ≤ T := by
    simpa [Finset.sum_const,nsmul_eq_mul] using lower.trans budget
  have floorBound : G.card ≤ ⌊T/δ⌋₊ := Nat.le_floor ((le_div_iff₀ hδ).mpr bound)
  have total := Finset.filter_card_add_filter_neg_card_eq_card (s:=S) narrow
  dsimp [G] at floorBound
  omega

/-- The area, angular-width, and exception budgets imply the
cell and edge tradeoff. Counts are viewed as reals to keep the geometric
bounds usable without prematurely rounding the number of grid cells. -/
theorem panel_tradeoff {cells good mixed exceptional intact paths h s : ℝ}
    (area : 3*cells ≤ 4*good) (angles : 4*mixed ≤ cells)
    (parts : good ≤ mixed + exceptional + intact)
    (missedCells : exceptional ≤ 2*h) (missedEdges : exceptional ≤ 2*s)
    (endpoints : intact ≤ 2*paths) : cells ≤ 4*(paths+min h s) := by
  rcases le_total h s with hh | hs
  · rw [min_eq_left hh]; linarith
  · rw [min_eq_right hs]; linarith

/-- In coordinates based at the intersection of an owner line with the
ideal panel, take the ideal edge parallel to the first coordinate axis.
This is its scalar triple product, before perturbing either endpoint. -/
theorem planar_determinant (dx dy dz u v len : ℝ) :
    dx*(v*0 - 0*0) + dy*(0*len - u*0) + dz*(u*0 - v*len) =
      -(dz*v*len) := by ring

#print axioms panel_tradeoff
#print axioms planar_determinant
#print axioms crossing
#print axioms lift_chord
#print axioms interval_budget
#print axioms exception_budget
end OwnerMeridians
