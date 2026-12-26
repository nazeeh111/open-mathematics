import WallCircuit

namespace Morgan.Bank.Road
open Sweep Arches DiskWords Comb

variable {r : Road} {a : Bool} {i j k : Nat}

theorem shift_total (r : Road) (k : Nat) (h : k < r.len)
    (f g : Nat → Int) (q : ∀ i, i < r.len → g i = f (r.shift k i)) :
    total g r.len = total f r.len := by
  suffices ∀ i, i ≤ r.len →
      total g i + total f k = if k+i ≤ r.len then total f (k+i)
        else total f r.len + total f (k+i-r.len) by
    have e := this r.len (Nat.le_refl _)
    by_cases z : k = 0
    · subst k; simpa [total] using e
    rw [if_neg (by omega),Nat.add_sub_cancel] at e
    omega
  intro i
  induction i with
  | zero => intro _; simpa [total] using (show total f k = if k ≤ r.len then total f k
      else total f r.len + total f (k-r.len) from (if_pos (Nat.le_of_lt h)).symm)
  | succ i ih =>
    intro l
    have e := ih (by omega)
    rw [total_step,q i l,shift,← Nat.add_assoc]
    by_cases w : k+i < r.len
    · rw [if_pos (by omega)] at e
      rw [if_pos w,if_pos (by omega),total_step]
      omega
    by_cases z : k+i = r.len
    · rw [if_pos (by omega),z] at e
      rw [if_neg w,if_neg (by omega),z,show r.len+1-r.len=1 by omega, Nat.sub_self,total_step]
      simp only [show total f 0 = 0 from rfl]
      omega
    rw [if_neg (by omega)] at e
    rw [if_neg w,if_neg (by omega),show k+i+1-r.len=k+i-r.len+1 by omega,total_step]
    omega

theorem Circuit.spin_roll (c : r.Circuit) (l : k < r.len) (u : i < r.len) :
    (r.roll k).spin a i = r.spin a (r.shift k i) := by
  have e : (r.roll k).chart.side i = r.chart.side (r.shift k i) := rfl
  unfold spin
  rw [e]
  simp only [roll,c.after_wall l u]

theorem Circuit.spin_bound (c : r.Circuit) (a : Bool) :
    total (r.spin a) r.len = 2 ∨ total (r.spin a) r.len = -2 := by
  obtain ⟨k,l,q⟩ := minimum (fun i => r.wall i a) c.pos
  have b : (r.roll k).startsLow a := by
    intro i u
    have w : r.shift k 0=k := if_pos l
    change r.wall (r.shift k 0) a ≤ _
    rw [w]
    exact q _ (shift_bound l (Nat.le_of_lt u))
  have h := (c.rotate l).whole b
  change total ((r.roll k).spin a) r.len = 2*r.chart.side (r.shift k 0) at h
  rw [shift_total r k l (r.spin a) _ (fun _ u => c.spin_roll l u)] at h
  rw [h]
  unfold Board.side
  split <;> decide

theorem Circuit.roll_step (c : r.Circuit) (l : k < r.len) (u : i < r.len) :
    (r.roll k).read i (i+1) = r.read (r.shift k i) (r.shift k i + 1) := by
  unfold read
  simp only [roll,c.after_wall l u,c.after_dir l u]
  rfl

theorem Circuit.roll_word (c : r.Circuit) (l : k < r.len) :
    (r.roll k).word = r.letters k (r.len-k) ++ r.letters 0 k := by
  have part (i j : Nat) (u : i+j ≤ r.len)
      (t : k+i+j ≤ r.len ∨ r.len ≤ k+i) :
      (r.roll k).letters i j = r.letters (r.shift k i) j := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [letters,letters,c.roll_step l (by omega)]
      congr 1
      by_cases z : j=0
      · subst j; rfl
      rw [ih _ (by omega) (by omega)]
      have e : r.shift k (i+1) = r.shift k i + 1 := by
        unfold shift
        (repeat' split) <;> omega
      rw [e]
  change (r.roll k).letters 0 r.len = _
  calc
    _ = (r.roll k).letters 0 (r.len-k) ++ (r.roll k).letters (r.len-k) k := by
      simpa [Nat.sub_add_cancel (Nat.le_of_lt l)] using
        (r.roll k).letters_split 0 (r.len-k) k
    _ = _ := by
      rw [part _ _ (by omega) (by omega),part _ _ (by omega) (by omega),
          show r.shift k 0=k from if_pos l,show r.shift k (r.len-k)=0 by
            unfold shift; split <;> omega]

end Morgan.Bank.Road
