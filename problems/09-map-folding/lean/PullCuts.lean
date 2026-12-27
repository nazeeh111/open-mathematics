import SealedSection

/-! Each untouched straight step sees the same net charge at every retained cut. The prefix computation runs backwards from the total on the far side of the shortcut. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {m : Nat}

theorem Clip.same_weight (d : r.Clip i j)
    (l : k < (r.clipped i j).len) (q : k≠i) :
    (r.clipped i j).weight k = r.weight (takeIndex i j k) := by
  have w := (d.plain l q).1
  change (if r.wall (takeIndex i j k) false < r.wall (takeIndex i j (k+1)) false
    then r.chart.side (takeIndex i j k) else -r.chart.side (takeIndex i j k))=_
  rw [w]
  rfl

theorem Clip.same_straight (d : r.Clip i j)
    (l : k < (r.clipped i j).len) (q : k≠i) :
    (r.clipped i j).straight k ↔ r.straight (takeIndex i j k) := by
  simp only [straight,clipped,(d.plain l q).1]

theorem Clip.same_signal (d : r.Clip i j)
    (l : k < (r.clipped i j).len) (q : k≠i)
    (h : m < (r.clipped i j).len) (u : m≠i) :
    (r.clipped i j).signal k m = r.signal (takeIndex i j k) (takeIndex i j m) := by
  obtain ⟨e,_,p,_⟩ := d.plain l q
  obtain ⟨f,_,s,_⟩ := d.plain h u
  unfold signal
  rw [d.same_weight h u,p,s]
  simp only [lo,hi,clipped,e,f]

theorem Clip.same_total (d : r.Clip i j) (a : r.Active) (b : (r.clipped i j).Active)
    (l : k < (r.clipped i j).len) (q : k≠i) (p : (r.clipped i j).straight k) :
    total ((r.clipped i j).signal k) (r.clipped i j).len =
      total (r.signal (takeIndex i j k)) r.len := by
  rw [(b k l p).2,(a _ (d.plain l q).2.1 ((d.same_straight l q).mp p)).2,
    d.same_weight l q]
  rfl

theorem Clip.same_prefix (d : r.Clip i j) (a : r.Active) (b : (r.clipped i j).Active)
    (l : k < (r.clipped i j).len) (q : k≠i) (p : (r.clipped i j).straight k)
    (v : n≤(r.clipped i j).len) :
    total ((r.clipped i j).signal k) n =
      total (r.signal (takeIndex i j k)) (takeIndex i j n) := by
  by_cases y : n≤i
  · rw [show takeIndex i j n=n from if_pos y]
    have aux (m : Nat) (u : m≤n) :
        total ((r.clipped i j).signal k) m = total (r.signal (takeIndex i j k)) m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [total_step,total_step,ih (by omega),d.same_signal l q (by omega) (by omega),
          show takeIndex i j m=m from if_pos (by omega)]
    exact aux n (Nat.le_refl _)
  generalize eq : (r.clipped i j).len-n=z
  induction z using Nat.strongRecOn generalizing n with
  | ind z ih =>
    by_cases e : n=(r.clipped i j).len
    · rw [e,d.last_index,d.same_total a b l q p]
    have h : n<(r.clipped i j).len := by omega
    have t := ih ((r.clipped i j).len-(n+1)) (by omega) h (by omega) rfl
    rw [(d.plain h (by omega)).1,total_step,total_step,
      d.same_signal l q h (by omega)] at t
    omega

theorem Clip.old_step (d : r.Clip i (j+1)) (l : k<r.len) (v : k<i ∨ j<k) :
    ∃ m, m < (r.clipped i (j+1)).len ∧ m≠i ∧ takeIndex i (j+1) m=k := by
  have := d.last
  have := d.dist
  rcases v with b|b
  · exact ⟨k,by simp only [clipped];omega,by omega,if_pos (by omega)⟩
  refine ⟨i+(k-j),by simp only [clipped];omega,by omega,?_⟩
  rw [takeIndex,if_neg (by omega)]
  omega

theorem Sealed.pull (s : r.Sealed i j) (d : r.Clip i (j+1))
    (a : r.Active) (b : (r.clipped i (j+1)).Active)
    (v : n≤(r.clipped i (j+1)).len) (h : (r.clipped i (j+1)).ClearCut n) :
    r.ClearCut (takeIndex i (j+1) n) := by
  have u := d.last
  have e : takeIndex i (j+1) n ≤ i ∨ j < takeIndex i (j+1) n := by
    unfold takeIndex; split <;> omega
  have y := d.bound v
  constructor
  · intro k l p
    by_cases w : k<i ∨ j<k
    · obtain ⟨m,t,f,rfl⟩ := d.old_step (by omega) w
      have q : m<n := by
        apply Classical.byContradiction
        intro ne
        have z : m≠n := by intro f1; subst m;omega
        have := d.strict (show n<m by omega)
        omega
      have r1 := (d.same_straight t f).mpr p
      rw [← d.same_prefix a b t f r1 v,← d.same_total a b t f r1,h.left m q r1]
    exact s.late (by omega) (by omega) p (by omega) y
  intro k l o p
  by_cases w : k<i ∨ j<k
  · obtain ⟨m,t,f,rfl⟩ := d.old_step o w
    have q : n≤m := by
      apply Classical.byContradiction
      intro ne
      have := d.strict (show m<n by omega)
      omega
    have r1 := (d.same_straight t f).mpr p
    rw [← d.same_prefix a b t f r1 v,h.right _ q t r1]
  exact s.early (by omega) (by omega) u p (by omega)

end Morgan.Bank.Road
