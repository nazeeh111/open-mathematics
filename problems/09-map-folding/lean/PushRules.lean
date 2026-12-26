import WriteTable

namespace Morgan.Packed
open Sweep Disk

variable {o : Outline} {i j z n x : Nat} {s t : Int}

@[simp] theorem select1 (x y : Row) : select 1 x y = x := rfl
@[simp] theorem select0 (x y : Row) : select 0 x y = y := rfl

theorem paid_zero (o : Outline) : Budgeted o 0 := by unfold Budgeted; omega

private theorem step_digit (w : fitsInt n s) (u : fitsInt n (s+sign x))
    (k : x < 2) :
    0 < digit n (s + sign x)+2*x ∧ digit n (s+sign x)+2*x-1 = digit n s := by
  unfold fitsInt at w u
  unfold digit
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;>
    simp only [sign,if_true,if_false,Nat.one_ne_zero] at * <;> omega

private theorem split_pos (p : Span o i j) : 0 < o.size :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) p.lt) p.mx

private theorem base_pos (n : Nat) : 0 < base n := by unfold base; omega

theorem write_leaf (h : Span o i (i+1)) (x : o.atom i = 2)
    (free : i = 1 ∨ s = 0) (cost : Budgeted o s) : Free o i (i+1) s := by
  intro C n k w
  apply w.mark h cost (m := 0) (by decide) (split_pos h) (base_pos n)
  rcases free with rfl|rfl <;>
    simp [entry,select_eq,leaf,row_blank,same,br,x]

theorem write_skip_pos (h : Span o i (j+1)) (f : o.pos i = true) (x : o.atom j < 2)
    (cost : Budgeted o (s + sign (o.atom j))) (b : Budgeted o s)
    (pos : i ≠ 0) (u : Free o i j s) : Free o i (j+1) (s + sign (o.atom j)) := by
  intro C n k w
  apply w.mark h cost (m := 1) (by decide) (split_pos h) (base_pos n)
  obtain ⟨small,eq⟩ := step_digit (w.money b) (w.money cost) x
  have k1 := fit_enc (w.money b)
  have l := u C n k w
  unfold PortAt at l
  simp [entry,select_eq,skip,num,f,br,row_single,same,less,pos,x,eq,small,k1,l]

theorem write_skip_left (h : Span o 0 (j+1)) (f : o.pos 0 = true)
    (x : o.atom j < 2) (u : Free o 0 j 0) : Free o 0 (j+1) 0 := by
  intro C n k w
  apply w.mark h (paid_zero o) (m := 1) (by decide) (split_pos h) (base_pos n)
  simp [entry,select_eq,skip,num,f,br,row_single,same,less,x,w.zero u]

theorem write_skip_neg (h : Span o i j) (f : o.pos i = false) (x : o.atom i < 2)
    (cost : Budgeted o (s+sign (o.atom i))) (b : Budgeted o s)
    (pos : i ≠ 0) (u : Free o (i+1) j s) : Free o i j (s+sign (o.atom i)) := by
  intro C n k w
  apply w.mark h cost (m := 1) (by decide) (split_pos h) (base_pos n)
  obtain ⟨small,eq⟩ := step_digit (w.money b) (w.money cost) x
  have k1 := fit_enc (w.money b)
  have l := u C n k w
  unfold PortAt at l
  simp [entry,select_eq,skip,num,f,br,row_single,same,less,pos,x,eq,small,k1,l]

theorem write_pass (h : Span o i (j+1)) (x : o.atom i < 2) (y : o.atom j = o.atom i)
    (u : Free o (i+1) j 0) : Free o i (j+1) 0 := by
  intro C n k w
  apply w.mark h (paid_zero o) (m := 2) (by decide) (split_pos h) (base_pos n)
  cases e : o.pos i <;> simp [entry,select_eq,matched,num,e,br,row_single,same,less,
    x,y,w.zero u]

theorem write_free (h : Span o 1 (j+1)) (x : o.atom j < 2) (cost : Budgeted o s)
    (u : Free o 1 j 0) : Free o 1 (j+1) s := by
  intro C n k w
  apply w.mark h cost (m := 3) (by decide) (split_pos h) (base_pos n)
  simp [entry,select_eq,infinity,num,w.turns.neg,br,row_single,same,less,x,w.zero u]

theorem write_middle_pos (h : Span o i j) (e : o.pos i = true) (cost : Budgeted o s)
    (l : i < z) (r : z+1 < j) (c : o.atom z = 3)
    (a : Free o i z s) (b : Free o (z+1) j 0) : Free o i j s := by
  intro C n k w
  have nz : i ≠ 1 := by intro v; rw [v,w.turns.neg] at e; contradiction
  have mx := h.mx
  apply w.mark h cost (m := 4) (z := z) (by decide) (by omega) (base_pos n)
  have t := a C n k w
  unfold PortAt at t
  simp [entry,select_eq,divide,num,e,br,row_both,same,less,nz,l,r,c,t,w.zero b]

theorem write_middle_neg (h : Span o i j) (e : o.pos i = false)
    (cost : Budgeted o s) (bt : Budgeted o t)
    (l : i < z) (r : z+1 < j) (c : o.atom z = 3) (ext : i = 1 ∨ s = t)
    (a : Free o i z 0) (b : Free o (z+1) j t) : Free o i j s := by
  intro C n k w
  have mx := h.mx
  apply w.mark h cost (m := 4) (z := z) (by decide) (by omega) (fit_enc (w.money bt))
  have f := b C n k w
  unfold PortAt at f
  rcases ext with rfl|rfl <;>
    simp [entry,select_eq,divide,num,e,br,row_both,same,less,l,r,c,w.zero a,f]

theorem write_upper_pos (h : Span o i j) (e : o.pos i = true) (bt : Budgeted o t)
    (l : i < z) (r : z < j) (c : o.atom i = 3)
    (a : Free o (i+1) z t) (b : Free o z j (-t)) : Free o i j 0 := by
  intro C n k w
  have mx := h.mx
  apply w.mark h (paid_zero o) (m := 5) (z := z) (by decide) (by omega) (fit_enc (w.money bt))
  have f := a C n k w
  have g := b C n k w
  unfold PortAt at f g
  simp [entry,select_eq,top,num,e,br,row_both,same,less,l,r,c,f,g,digits (w.money bt),
    Nat.sub_add_cancel (show 1 ≤ j by omega)]

theorem write_upper_neg (h : Span o i (j+1)) (e : o.pos i = false) (bt : Budgeted o t)
    (l : i < z) (r : z < j+1) (c : o.atom j = 3) (cost : Budgeted o s)
    (ext : i = 1 ∨ s = 0)
    (a : Free o i z t) (b : Free o z j (-t)) : Free o i (j+1) s := by
  intro C n k w
  have mx := h.mx
  apply w.mark h cost (m := 5) (z := z) (by decide) (by omega) (fit_enc (w.money bt))
  have f := a C n k w
  have g := b C n k w
  unfold PortAt at f g
  rcases ext with rfl|rfl <;>
    simp [entry,select_eq,top,num,e,br,row_both,same,less,l,r,c,f,g,digits (w.money bt)]

theorem write_lower_pos (h : Span o i (j+1)) (e : o.pos i = true)
    (l : i < z) (r : z < j+1) (c : o.atom j = 3) (cost : Budgeted o s)
    (a : Free o i z s) (b : Free o z j 0) : Free o i (j+1) s := by
  intro C n k w
  have mx := h.mx
  have nz : i ≠ 1 := by intro v; rw [v,w.turns.neg] at e; contradiction
  apply w.mark h cost (m := 6) (z := z) (by decide) (by omega) (base_pos n)
  have f := a C n k w
  unfold PortAt at f
  simp [entry,select_eq,bot,num,e,br,row_both,same,less,l,r,c,f,w.zero b,nz]

theorem write_lower_neg (h : Span o i j) (e : o.pos i = false)
    (l : i < z) (r : z < j) (c : o.atom i = 3) (cost : Budgeted o s) (nz : i ≠ 1)
    (a : Free o (i+1) z 0) (b : Free o z j s) : Free o i j s := by
  intro C n k w
  have mx := h.mx
  apply w.mark h cost (m := 6) (z := z) (by decide) (by omega) (base_pos n)
  have f := b C n k w
  unfold PortAt at f
  simp [entry,select_eq,bot,num,e,br,row_both,same,less,l,r,c,w.zero a,f,nz]

end Morgan.Packed
