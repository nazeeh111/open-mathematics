import StairResidue

/-! A horizontal cut has two adjacent boundary rows. A row touching
the cut persists for d levels. Whenever the boundary deficit is
smaller than either width and the neighboring row is full, the
boundary must itself be full. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs.Rack
open Finset

variable {d W H V k l K L t s : ℕ} {ι : Type} {S : Finset ι} {B : ι → Band}

theorem bound (P : Rack d W H k l) (t : ℕ) : P.cost t≤W := P.limit t

private theorem front (B : ι → Band) (S : Finset ι) (h : t<s) :
    active S B s 0≤active S B s t := by
  apply sum_le_sum
  intro i _
  unfold Band.load
  split
  · rename_i h0
    have bound₀ := h0.2
    unfold Band.high at bound₀
    have pos : 0<(B i).rows := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,zero_mul] at bound₀
      omega
    have := Nat.le_mul_of_pos_left s pos
    rw [if_pos (by unfold Band.high; omega)]
  · exact Nat.zero_le _

private theorem back (fit : ∀ i ∈ S, (B i).high s≤H) (h : t<H) (close : H≤t+s) :
    active S B s (H-1)≤active S B s t := by
  apply sum_le_sum
  intro i hi
  unfold Band.load
  split
  · rename_i endAt
    have room := fit i hi
    unfold Band.high at room endAt
    have pos : 0<(B i).rows := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,zero_mul] at endAt
      omega
    have := Nat.le_mul_of_pos_left s pos
    rw [if_pos (by unfold Band.high; omega)]
  · exact Nat.zero_le _

private theorem jump {x y X Y : ℕ} (d : ℕ) (a : x≤X) (b : y≤Y) :
    d*x+(d-1)*y=d*X+(d-1)*Y ∨ d*x+(d-1)*y+(d-1)≤d*X+(d-1)*Y := by
  rcases lt_or_eq_of_le a with lt|e
  · have h := Nat.mul_le_mul_left d lt
    rw [Nat.mul_succ] at h
    have := Nat.mul_le_mul_left (d-1) b
    omega
  rw [e]
  rcases lt_or_eq_of_le b with lt|eq
  · have h := Nat.mul_le_mul_left (d-1) lt
    rw [Nat.mul_succ] at h
    omega
  · exact Or.inl (by rw [eq])

theorem start_jump (P : Rack d W H k l) (h : t<d) :
    P.cost 0=P.cost t ∨ P.cost 0+(d-1)≤P.cost t :=
  jump d (front P.B P.S h) (front P.B P.T (show t<d+1 by omega))

theorem end_jump (P : Rack d W H k l) (h : t<H) (close : H≤t+d) :
    P.cost (H-1)=P.cost t ∨ P.cost (H-1)+(d-1)≤P.cost t :=
  jump d (back P.first h close) (back P.second h (by omega))

theorem next_to_cut (hd : 3≤d) (P : Rack d W H k l) (Q : Rack d W V K L)
    (total : H+V=height d) (pos : 0<H) (more : 0<V)
    (full : ∀ t<H+V, t ∉ marks d → (P.above Q).cost t=W)
    (near : ∀ t<H+V, W<(P.above Q).cost t+(d-1)) :
    P.cost (H-1)=W ∧ Q.cost 0=W := by
  constructor
  · by_cases marker : H-1 ∈ marks d
    · obtain ⟨i,hi,e⟩ := mem_image.mp marker
      have room := mark_room d (mem_range.mp hi)
      have adj := adjacent (by omega : 0<d) (mem_range.mp hi)
      rw [e] at room adj
      have inside : (H-1-1)<H := by omega
      have small := near (H-1) (by omega)
      rw [bottom P Q (by omega : H-1<H)] at small
      have inner := full (H-1-1) (by omega) adj.2.1
      rw [bottom P Q inside] at inner
      rcases end_jump P inside (by omega) with eq|lt <;> omega
    · have := full (H-1) (by omega) marker
      rwa [bottom P Q (by omega : H-1<H)] at this
  · by_cases marker : H ∈ marks d
    · obtain ⟨i,hi,e⟩ := mem_image.mp marker
      have room := mark_room d (mem_range.mp hi)
      have adj := adjacent (by omega : 0<d) (mem_range.mp hi)
      rw [e] at room adj
      have small := near H (by omega)
      rw [top P Q le_rfl,Nat.sub_self] at small
      have inner := full (H+1) (by omega) adj.2.2.2
      rw [top P Q (Nat.le_succ H),show H+1-H=1 by omega] at inner
      rcases start_jump Q (by omega : 1<d) with eq|lt <;> omega
    · have := full H (by omega) marker
      rwa [top P Q le_rfl,Nat.sub_self] at this

theorem close_mark (hd : 0<d) (p : 0<H) (h : H<height d) :
    ∃ t ∈ marks d, (t<H ∧ H≤t+d) ∨ (H≤t ∧ t<H+d) := by
  let j := (H-1)/(d+1)
  have low : j*(d+1)≤H-1 := Nat.div_mul_le_self _ _
  have high : H-1<(j+1)*(d+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self j)
  have total : height d=d*(d+1)+d := by unfold height; ring
  rcases lt_or_ge j d with lt|ge
  · refine ⟨tick d j,mem_image_of_mem _ (mem_range.mpr lt),?_⟩
    rw [tick_value]
    rw [add_mul,one_mul] at high
    omega
  · refine ⟨tick d (d-1),mem_image_of_mem _ (mem_range.mpr (by omega)),?_⟩
    have endAt := tick_add d (d-1)
    rw [Nat.sub_add_cancel hd] at endAt
    have := Nat.mul_le_mul_right (d+1) ge
    omega

#print axioms next_to_cut
#print axioms close_mark
end PalletLoading.Support.Sampling.Profile.Stairs.Rack
