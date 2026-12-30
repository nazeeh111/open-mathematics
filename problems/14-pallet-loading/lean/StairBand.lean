import FifteenGrid

/-! A band is one rectangular grid projected onto the height axis.
It contributes the same number of columns throughout its height.
Cumulative counts allow a single omitted block of rows. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset

structure Band where
  low : ℕ
  cols : ℕ
  rows : ℕ

namespace Band

def high (B : Band) (s : ℕ) := B.low+B.rows*s
def mass (B : Band) := B.cols*B.rows
def load (B : Band) (s t : ℕ) :=
  if B.low≤t ∧ t<B.high s then B.cols else 0

private def prior (B : Band) (s t : ℕ) :=
  (range B.rows).filter fun j => B.low+j*s<t

def started (B : Band) (s t : ℕ) := B.cols*(B.prior s t).card

variable {B : Band} {d s t y D : ℕ}

theorem none (B : Band) (s : ℕ) : B.started s 0=0 := by
  simp [started,prior]

private theorem end_bound {i : ℕ} (x : ℕ) (lt : i<B.rows) :
    B.low+i*x+x≤B.high x := by
  rw [high,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _

theorem all (e : B.high s<t+s) : B.started s t=B.mass := by
  have eq : B.prior s t=range B.rows := by
    apply filter_true_of_mem
    intro i hi
    have := end_bound s (mem_range.mp hi)
    omega
  rw [started,eq,card_range,mass]

private theorem enter {u : ℕ}
    (hits : ∀ i, t≤B.low+i*s → B.low+i*s<u →
      B.low+i*s≤y ∧ y<B.low+i*s+s) :
    B.started s u≤B.started s t+B.load s y := by
  by_cases old : B.prior s u⊆B.prior s t
  · exact (Nat.mul_le_mul_left B.cols (card_le_card old)).trans (Nat.le_add_right _ _)
  obtain ⟨i,hi,late⟩ := not_subset.mp old
  have interval (j) (hj : j ∈ B.prior s u) (miss : j ∉ B.prior s t) :
      B.low+j*s≤y ∧ y<B.low+j*s+s := by
    obtain ⟨mem,lt⟩ := mem_filter.mp hj
    exact hits j (le_of_not_gt fun q => miss (mem_filter.mpr ⟨mem,q⟩)) lt
  have own := interval i hi late
  have sub : B.prior s u ⊆ insert i (B.prior s t) := by
    intro j hj
    rw [mem_insert]
    by_cases early : j ∈ B.prior s t
    · exact Or.inr early
    have other := interval j hj early
    left
    rcases lt_trichotomy i j with lt|eq|gt
    · have := Nat.mul_le_mul_right s lt
      rw [Nat.succ_mul] at this
      omega
    · exact eq.symm
    · have := Nat.mul_le_mul_right s gt
      rw [Nat.succ_mul] at this
      omega
  have active : B.low≤y ∧ y<B.high s := by
    have := end_bound s (mem_range.mp (mem_filter.mp hi).1)
    omega
  have cap := card_le_card sub
  rw [card_insert_of_not_mem late] at cap
  rw [started,started,load,if_pos active,← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ cap

theorem ordinary (B : Band) (d s t : ℕ) (hd : 0<d) (le : d≤s) :
    B.started s (t+d)≤B.started s t+B.load s (t+d-1) :=
  enter (by intro i x y; omega)

theorem single (B : Band) (lo : t≤y) (hi : y<t+d) :
    B.started d (t+1)≤B.started d t+B.load d y :=
  enter (by intro i x z; omega)

theorem extra (B : Band) (lo : t≤y) (hi : y<t+d) :
    B.started d (t+d+1)≤B.started d t+B.load d y+B.load d (t+d) := by
  have first := B.single lo hi
  have last : B.started d (t+d+1)≤B.started d (t+1)+B.load d (t+d) :=
    enter (by intro i x z; omega)
  omega

theorem area (e : B.high s≤D) :
    (∑ t ∈ range D, B.load s t)=B.mass*s := by
  have eq : (range D).filter (fun t => B.low≤t ∧ t<B.high s)=Ico B.low (B.high s) := by
    ext t
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  unfold load
  rw [← sum_filter,eq,sum_const,smul_eq_mul,Nat.card_Ico,high,Nat.add_sub_cancel_left,mass]
  ring

/-- Every vertical tile hits exactly one selected row. -/
theorem marked (B : Band) (d : ℕ) (fit : B.high (d+1)≤d*(d+2)) :
    (∑ i ∈ range d, B.load (d+1) ((i+1)*(d+1)-1))=B.mass := by
  let s := d+1
  have pos : 0<s := Nat.succ_pos _
  have large : d*(d+2)+1=(d+1)*s := by unfold s; ring
  have less : B.high s/s≤d := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul pos).mpr (show B.high s<(d+1)*s by
      change B.high s≤d*(d+2) at fit
      omega))
  have eq : (range d).filter (fun i => B.low≤(i+1)*s-1 ∧ (i+1)*s-1<B.high s)=
      Ico (B.low/s) (B.high s/s) := by
    ext i
    have a : B.low/s<i+1 ↔ B.low<(i+1)*s := Nat.div_lt_iff_lt_mul pos
    have b : i+1≤B.high s/s ↔ (i+1)*s≤B.high s := Nat.le_div_iff_mul_le pos
    have p : 0<(i+1)*s := Nat.mul_pos (Nat.succ_pos i) pos
    have u : B.low≤(i+1)*s-1 ↔ B.low/s≤i :=
      ⟨fun h => Nat.lt_succ_iff.mp (a.mpr (by omega)),fun h => by
        have := a.mp (Nat.lt_succ_iff.mpr h)
        omega⟩
    have v : (i+1)*s-1<B.high s ↔ i<B.high s/s :=
      ⟨fun h => b.mpr (by omega),fun h => by have := b.mp h; omega⟩
    simp only [mem_filter,mem_range,mem_Ico,u,v]
    omega
  have shift : B.high s/s=B.low/s+B.rows := by
    rw [high,mul_comm B.rows,Nat.add_mul_div_left _ _ pos]
  change (∑ i ∈ range d, B.load s ((i+1)*s-1))=B.mass
  unfold load
  rw [← sum_filter,eq,sum_const,smul_eq_mul,Nat.card_Ico,shift,Nat.add_sub_cancel_left,mass,mul_comm]

end Band
#print axioms Band.ordinary
#print axioms Band.extra
#print axioms Band.area
#print axioms Band.marked
end PalletLoading.Support.Sampling.Profile.Stairs
