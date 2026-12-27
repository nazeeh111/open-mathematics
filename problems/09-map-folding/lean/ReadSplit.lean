import ReadTable
namespace Morgan.Packed
open Sweep Disk

variable {o : Outline} {n k p i j s z t : Nat} {atom dir : Nat → Nat}
  {uses : Nat → Prop}

theorem middle (u : Test o n k atom uses) (h : Span o i j) (bs : s < base n)
    (bt : t < base n) (r : Rows uses (divide n k i j s (o.pos i).toNat z t (atom z))) :
    Accept o i j (decode n s) := by
  have b := u.hi h
  have l := u.lo h
  simp only [divide,row_both,times,less_iff,same_iff] at r
  obtain ⟨⟨⟨a,c⟩,e⟩,f,g⟩ := r
  rw [u.read _ (by omega)] at e
  cases step : o.pos i
  · simp [step,br] at f g
    apply divide_neg u.turn h step e (t := decode n (if (if i = 1 then 1 else 0) = 0 then s else t))
    · by_cases b : i = 1 <;> simp [b]
    · exact u.zero (by omega) (by omega) f
    · apply u.sub (by omega) (by omega) (by (repeat' split) <;> omega)
      simpa [same] using g
  have neg : i ≠ 1 := by intro a; rw [a,u.turn.neg] at step; contradiction
  simp [step,br,same,neg] at f g
  exact divide_pos u.turn h step e (u.sub (by omega) (by omega) bs f) (u.zero (by omega) (by omega) g)

theorem upper (u : Test o n k atom uses) (h : Span o i j) (bt : t < base n)
    (r : Rows uses (top n k i j (centerAt n i s) (o.pos i).toNat z t
       (atom (tops (o.pos i).toNat i j)))) :
    Accept o i j (decode n s) := by
  have b := u.hi h
  have l := u.lo h
  have bt' : 2*width n-t < base n := by unfold base; omega
  have neg : decode n (2*width n-t) = -decode n t := by
    unfold base at bt
    unfold decode
    omega
  simp only [top,row_both,times,less_iff,same_iff] at r
  obtain ⟨⟨⟨⟨e,bv⟩,lo⟩,hi⟩,f,g⟩ := r
  cases j with
  | zero => omega
  | succ j =>
    have hj : j < width n := b
    cases step : o.pos i
    · simp [tops,step,br,u.read j hj] at e f g
      have v := u.sub (i:=z) (j:=j) (by omega) (by omega) bt' g
      rw [neg] at v
      exact top_neg u.turn h step e (zero_iff bv) (u.sub (by omega) (by omega) bt f) v
    have nv : i ≠ 1 := by intro a; rw [a,u.turn.neg] at step; contradiction
    simp [tops,step,br,u.read i l] at e f g
    have v := u.sub (i:=z) (j:=j+1) (by omega) (by omega) bt' g
    rw [neg] at v
    rw [(zero_iff bv).resolve_left nv]
    exact top_pos u.turn h step e (u.sub (by omega) (by omega) bt f) v

theorem lower (second : o.atom 1 = 2) (u : Test o n k atom uses) (h : Span o i j) (bs : s < base n)
    (r : Rows uses (bot n k i j (centerAt n i s) (o.pos i).toNat z
       (atom (bots (o.pos i).toNat i j)))) :
    Accept o i j (decode n s) := by
  have b := u.hi h
  have l := u.lo h
  simp only [bot,row_both,times,less_iff,same_iff] at r
  obtain ⟨⟨⟨e,lo⟩,hi⟩,f,g⟩ := r
  cases j with
  | zero => omega
  | succ j =>
    have hj : j < width n := b
    cases step : o.pos i
    · simp [bots,step,br,u.read i l] at e
      have nv : i ≠ 1 := by
        intro neq
        subst i
        omega
      simp [step,br,centerAt,same,nv] at f g
      exact bottom_neg u.turn h step e (u.zero (by omega) (by omega) f)
        (u.sub (by omega) (by omega) bs g)
    have nv : i ≠ 1 := by intro a; rw [a,u.turn.neg] at step; contradiction
    simp [bots,step,br,centerAt,same,nv,u.read j hj] at e f g
    exact bottom_pos u.turn h step e (u.sub (by omega) (by omega) bs f)
        (u.zero (by omega) (by omega) g)

theorem interval (second : o.atom 1 = 2) (u : Test o n k atom uses) (small : Small n k i j s)
    (ba : t < 7*base n*base n)
    (d : ∀ x, x ≤ width n → dir x = (o.pos x).toNat)
    (r : Rows uses (table n k i j s t dir atom)) :
    Accept o i j (decode n s) := by
  unfold table Rows at r
  dsimp only at r
  obtain ⟨a,v⟩ := r
  rw [times] at a
  have h := active_decoded a.1 small.lo small.hi u.length d
  have p : Rows uses (entry n k i j s (t%7) (t/7%base n) (t/7/base n) dir atom) :=
    ⟨a.2,v⟩
  unfold entry at p
  dsimp only at p
  rw [d i small.lo] at p
  rcases dichotomy p with q | p
  · exact read_leaf u h q
  rcases dichotomy p with q | p
  · exact read_skip u h q
  rcases dichotomy p with q | p
  · exact read_match u h q
  rcases dichotomy p with q | p
  · exact read_free u h q
  rcases dichotomy p with q | p
  · exact middle u h small.bal (choice ba) q
  rcases dichotomy p with q | q
  · exact upper u h (choice ba) q
  exact lower second u h small.bal q

end Morgan.Packed
