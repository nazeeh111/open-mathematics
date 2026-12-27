import GridBatches
import GridTail

/-! Completing any number of common returns. The final segment has
a separate count in each position of a row. -/

namespace PalletLoading.Staggered
open Finset

variable {a b d s t q m z K h x i v c : ℕ}

def need (a m q h t j : ℕ) := demands a m q j-h*t
def remaining (m q z b j : ℕ) := (loadAt m q j-z)*b

theorem final_sum (qp : 0<q) (lb : z≤m/q) (b : ℕ) :
    total q (remaining m q z b) + q*z*b=m*b := by
  have lower (j : ℕ) : z ≤ loadAt m q j := by unfold loadAt;omega
  have eq := load_sum m qp
  have hx : (∑ j ∈ range q, (loadAt m q j-z))+q*z=m := by
    calc
      _ = ∑ j ∈ range q, (loadAt m q j-z+z) := by
        rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
      _ = m := by simp only [Nat.sub_add_cancel (lower _)]; exact eq
  unfold total remaining
  rw [←sum_mul,←Nat.add_mul,hx]

theorem need_sum (qp : 0<q) (area : s*t=m*a+q)
    (below : h*t < m/q*a+1) :
    total q (need a m q h t) + q*h*t=s*t ∧ 0<total q (need a m q h t) := by
  have lt (j : ℕ) : h*t < demands a m q j := by
    have z := Nat.mul_le_mul_right a (show m/q ≤ loadAt m q j by unfold loadAt;omega)
    unfold demands
    omega
  constructor
  · calc
      _ = ∑ j ∈ range q, (need a m q h t j + h*t) := by
        rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.mul_assoc q]
        rfl
      _ = s*t := by
        simp only [need,Nat.sub_add_cancel (lt _).le]
        exact demands_sum qp area
  · have hp : need a m q h t 0 > 0 := Nat.sub_pos_of_lt (lt 0)
    exact lt_of_lt_of_le hp (single_le_sum (f:=need a m q h t) (by intros;omega)
      (mem_range.mpr qp))

theorem finish_bounds (tp : 0<t) (qp : 0<q) (ta : t+q<a) (sa : s+q<a)
    (area : s*t=m*a+q) (wide : 2≤K) (qm : q≤m)
    (budget : z≤(K-1)*(K-1)) (earlier : z=0 ∨ q*(K-1+z)<m)
    (hh : h=turn a t z) :
    ∃ S, s=q*h+S ∧ Segment S t q (need a m q h t) ∧ z<m/q := by
  have low : z<m/q := by
    rcases earlier with eq|lt
    · rw [eq]
      exact (Nat.le_div_iff_mul_le qp).2 (by simpa)
    have b : K-1+z≤m/q := (Nat.le_div_iff_mul_le qp).2 (by rw [Nat.mul_comm];exact lt.le)
    omega
  have below : h*t < m/q*a+1 := by
    by_cases ze : z=0
    · simp [hh,turn,ze]
    have l := Nat.mul_le_mul_right a (show z+1≤m/q from low)
    rw [Nat.succ_mul] at l
    have b := (turn_bounds (a:=a) tp (show 0<z by omega)).2
    rw [hh]
    omega
  obtain ⟨eq,pos⟩ := need_sum qp area below
  have sq : q*h < s := by
    by_contra! bad
    have := Nat.mul_le_mul_right t bad
    omega
  obtain ⟨S,Sdef⟩ := Nat.exists_eq_add_of_le sq.le
  refine ⟨S,Sdef,⟨by omega,?_,?_,?_⟩,low⟩
  · rw [Sdef,Nat.add_mul] at eq
    omega
  · intro j _
    have u := tail_size tp qp qm ta sa area wide budget earlier hh
    have z := Nat.mul_le_mul_right a (show m/q ≤ loadAt m q j by unfold loadAt;omega)
    unfold need demands
    omega
  · intro j _
    have := Nat.mul_le_mul_right a (load_dec m q j)
    unfold need demands
    omega

theorem finish_block (side : b=d*a+1) (qp : 0<q) (cap : m≤q*d)
    (maximal : m≤q*(K+z)) (lb : z<m/q) (bal : x+z*b=h*t*d)
    (seg : Segment s t q (need a m q h t)) :
    Block a b d s t q (K*b) x (need a m q h t) (remaining m q z b) := by
  have work (j : ℕ) (hj : j<q) :
      x+(need a m q h t j-1)*d ≤ remaining m q z b j ∧
      remaining m q z b j ≤ x+need a m q h t j*d := by
    have pos := lt_of_lt_of_le seg.pos (seg.minimum _ hj)
    have high := load_le cap qp j
    have low : z ≤ loadAt m q j := by unfold loadAt;omega
    have q1 : need a m q h t j + h*t = loadAt m q j*a+1 := by
      unfold need demands at pos ⊢
      omega
    have q2 := congrArg (· * d) q1
    dsimp only at q2
    rw [Nat.add_mul,Nat.add_mul,one_mul] at q2
    have dec : (need a m q h t j-1)*d + d = need a m q h t j*d := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left d pos
      omega
    have k : remaining m q z b j + z*b = loadAt m q j*a*d+loadAt m q j := by
      unfold remaining
      rw [← Nat.add_mul,Nat.sub_add_cancel low,side]
      ring
    omega
  refine ⟨seg,qp,side,fun j hj => (work j hj).1,fun j hj => (work j hj).2,?_,?_⟩
  · intro j _
    have := load_le maximal qp j
    exact Nat.mul_le_mul_right _ (show loadAt m q j-z≤K by omega)
  · intro j _
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (load_dec m q j) _)

#print axioms finish_bounds
#print axioms finish_block
end PalletLoading.Staggered
