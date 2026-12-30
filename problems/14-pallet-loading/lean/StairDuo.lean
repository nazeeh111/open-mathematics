import StairLight

/-! At equality in the record count we have one pair in each
orientation. Each pair determines every corresponding row count. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Projection

variable {d g q e m : ℕ} {R : Fin m → Run} {t : Bool} {r s : Run}

def profile (d g : ℕ) (R : Fin m → Run) (t : Bool) :=
  active (group (expand R (long d g)) t) (castBand d g R) (if t then d+1 else d)

structure Duo (d g : ℕ) (R : Fin m → Run) (t : Bool) (r s : Run) : Prop where
  left : r.Good d g
  right : s.Good d g
  first : r.turned=t
  second : s.turned=t
  number : (∑ i ∈ side R t, (R i).times)=r.times+s.times
  light : ∀ y, profile d g R t y=
    r.light d g (if t then d+1 else d) y+s.light d g (if t then d+1 else d) y
  twice : (∑ i, (R i).twice t)=r.twice t+s.twice t

theorem Duo.symm (u : Duo d g R t r s) : Duo d g R t s r :=
  ⟨u.right,u.left,u.second,u.first,u.number.trans (add_comm _ _),
    fun y => (u.light y).trans (add_comm _ _),u.twice.trans (add_comm _ _)⟩

theorem Sharp.duo (ok : Sharp d g q e R) (p : Parameters d g q e) (low : m≤4) (t : Bool) :
    ∃ r s, Duo d g R t r s := by
  obtain ⟨h,v,_⟩ := ok.tight p low
  have q : (side R t).card=2 := by cases t; exact h; exact v
  obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp q
  have first : (R i).turned=t := (mem_filter.mp (show i ∈ side R t by rw [eq]; simp)).2
  have second : (R j).turned=t := (mem_filter.mp (show j ∈ side R t by rw [eq]; simp)).2
  refine ⟨R i,R j,ok.good _,ok.good _,first,second,?_,?_,?_⟩
  · simp [eq,ne]
  · intro y
    let z := if t then d+1 else d
    have same : profile d g R t y=∑ i ∈ side R t, (R i).light d g z y := by
      rw [profile,active,group,sum_filter,Fintype.sum_sigma,side,sum_filter]
      apply sum_congr rfl
      intro k _
      have turn (a : Fin (R k).times) : (expand R (long d g) ⟨k,a⟩).turned=(R k).turned := rfl
      by_cases c : (R k).turned=t
      · simp only [turn,c,if_pos rfl]
        rfl
      · simp [turn,c]
    rw [same]
    simp [eq,ne,z]
  · have same : (∑ i, (R i).twice t)=∑ i ∈ side R t, (R i).twice t := by
      rw [side,sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases h : (R k).turned=t <;> simp [Run.twice,h]
    rw [same]
    simp [eq,ne]

theorem Duo.vertical (u : Duo d g R true r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) : r.times=d ∧ s.times=d := by
  have ab : short d g<long d g := by have := p.toScale.shift; have := p.positive; omega
  have x := capacity (Scale.ha _ _) ab u.left
  have y := capacity (Scale.ha _ _) ab u.right
  simp [u.first,u.second] at x y
  have z := (ok.numbers p).2
  rw [u.number] at z
  omega

theorem Duo.horizontal (u : Duo d g R false r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) : d+2≤r.times+s.times ∧ r.times≤d+1 ∧ s.times≤d+1 := by
  have ab : short d g<long d g := by have := p.toScale.shift; have := p.positive; omega
  have x := capacity (Scale.ha _ _) ab u.left
  have y := capacity (Scale.ha _ _) ab u.right
  have z := (ok.numbers p).1
  rw [u.number] at z
  omega

theorem Duo.single (u : Duo d g R false r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) (one : s.times=1) : r.times=d+1 := by
  obtain ⟨_,_,_⟩ := u.horizontal ok p
  omega

theorem Sharp.at_marks (ok : Sharp d g q e R) (p : Parameters d g q e) {i : ℕ} (hi : i<d) :
    profile d g R false (tick d i)=fixedCols d g q e ∧
    profile d g R true (tick d i)=Stairs.peak d q e := by
  have mem : tick d i ∈ marks d := mem_image_of_mem _ (mem_range.mpr hi)
  obtain ⟨a,b⟩ := p.threshold.rows (ok.trace p) le_rfl
  exact ⟨(a _ mem).1,le_antisymm (b _ (marks_sub d mem)) (a _ mem).2⟩

theorem Sharp.full (ok : Sharp d g q e R) (p : Parameters d g q e)
    {i j : ℕ} (hi : i≤d) (hj : j<d) :
    d*profile d g R false (i*(d+1)+j)+(d-1)*profile d g R true (i*(d+1)+j)=columns d g := by
  have inR : i*(d+1)+j ∈ range (Stairs.height d) := by
    rw [mem_range,show Stairs.height d=d*(d+1)+d by unfold Stairs.height; ring]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hi) hj
  have outM : i*(d+1)+j ∉ marks d := by
    intro h
    obtain ⟨z,_,eq⟩ := mem_image.mp h
    have m := tick_mod d z
    rw [eq,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : j<d+1)] at m
    omega
  exact (ok.trace p).full p.threshold.sum
    (fun z hz => ((p.threshold.rows (ok.trace p) le_rfl).1 z hz).1) inR outM

#print axioms Sharp.duo
#print axioms Sharp.at_marks
#print axioms Sharp.full
end PalletLoading.Support.Sampling.Profile.Runs
