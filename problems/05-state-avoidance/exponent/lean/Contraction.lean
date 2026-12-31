import Gates

namespace Avoidance

private theorem at_most_mean {X : Type} (G : List X) (pos : 0 < G.length)
    (f : X → Nat) : ∃ g ∈ G, G.length * f g ≤ count G f := by
  apply Classical.byContradiction
  intro no
  have lo : ∀ g ∈ G, count G f + 1 ≤ G.length * f g :=
    fun g hg => Nat.lt_of_not_ge (fun c => no ⟨g,hg,c⟩)
  have h : count G (fun _ => count G f + 1) ≤ count G (fun g => G.length * f g) :=
    count_le lo
  rw [count_const,count_mul,Nat.mul_succ] at h
  omega

variable {S A : Type} [DecidableEq S]
variable {δ : S → A → S} {Q P D : List S} {p : List A} {q : S} {G : List (List A)}

namespace Frame
variable (F : Frame δ Q P D p q G)
include F

theorem average (B : List S) (u v : List A) (safe : pre δ P q v = 0) :
    count G (fun g => pre δ B q ((u++p)++g++v)) =
      pre δ D q v * exits δ B P (u++p) := by
  let y := fun x => run δ x (u++p)
  let f := fun x => test (run δ x v) q
  have val : ∀ x, count G (fun g => f (run δ (y x) g)) =
      pre δ D q v * (if y x ∈ P then 0 else 1) := by
    intro x
    have mem : y x ∈ P ∨ y x ∈ D := by
      unfold y
      rw [run_app]
      exact F.project _
    rcases mem with h|h
    · rw [if_pos h,Nat.mul_zero]
      apply count_zero.mpr
      intro g hg
      have m := (pre_zero ..).mp safe _ (F.stays g hg _ h)
      exact if_neg m
    · rw [if_neg (F.disjoint _ h),Nat.mul_one, ← count_map G (run δ (y x)) f]
      exact count_perm (F.uniform _ h) f
  have words (g : List A) : pre δ B q ((u++p)++g++v) =
      count B (fun x => f (run δ (y x) g)) := by
    simp only [pre,f,y,run_app]
  simp only [words]
  rw [count_swap G B (fun g x => f (run δ (y x) g))]
  unfold exits
  rw [← count_mul]
  exact count_congr fun x _ => val x

theorem shrink (u v : List A) (lu : u.length ≤ Q.length) (t : Nat)
    (ht : pre δ D q v = t) (pos : 0 < t) (safe : pre δ P q v = 0)
    (gap : t * exits δ P P (u++p) < entry δ D P (u++p)) :
    ∃ w : List A, w.length ≤ v.length + 3*Q.length ∧
      pre δ P q w = 0 ∧ pre δ D q w < t ∧
      t * (entry δ D P (u++p) - t * exits δ P P (u++p)) ≤
        D.length * (t - pre δ D q w) := by
  let B := weighted D P t
  let z := fun g => (u++p)++g++v
  obtain ⟨g,hg,h⟩ := at_most_mean G (by rw [F.length_eq]; exact F.positive)
    (fun g => pre δ B q (z g))
  change G.length * pre δ (weighted D P t) q (z g) ≤
    count G (fun a => pre δ B q ((u++p)++a++v)) at h
  rw [F.length_eq,F.average B u v safe,ht] at h
  have pp : pre δ (weighted D P t) q (z g) =
      pre δ D q (z g) + t * pre δ P q (z g) := count_weighted D P t _
  have ex : exits δ B P (u++p) =
      exits δ D P (u++p) + t * exits δ P P (u++p) := count_weighted D P t _
  have bal := balance δ D P (u++p)
  have lt : exits δ B P (u++p) < D.length := by omega
  have h' : D.length * pre δ (weighted D P t) q (z g) < D.length * t := by
    rw [Nat.mul_comm D.length t]
    exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left lt pos)
  have small : pre δ (weighted D P t) q (z g) < t := by
    exact Nat.lt_of_not_ge fun le => Nat.not_le_of_lt h' (Nat.mul_le_mul_left _ le)
  have zero : pre δ P q (z g) = 0 := by
    by_cases c : pre δ P q (z g) = 0
    · exact c
    have e := Nat.mul_le_mul_left t (show 1 ≤ pre δ P q (z g) by omega)
    rw [Nat.mul_one] at e
    omega
  rw [zero,Nat.mul_zero,Nat.add_zero] at pp
  refine ⟨z g,?_,zero,by omega,?_⟩
  · have := F.glen _ hg
    have := F.plen
    simp only [z,List.length_append]
    omega
  · have sub : entry δ D P (u++p) - t * exits δ P P (u++p) =
        D.length - exits δ B P (u++p) := by omega
    rw [sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_comm t D.length]
    rw [pp] at h
    omega

theorem upper (reach : ∀ x y, ∃ w, run δ x w = y)
    (sync : ∃ w y, ∀ x, run δ x w = y)
    (s : Nat) (root : D.length ≤ s*s) :
    ∃ w : List A, w.length ≤ (7+18*s)*Q.length ∧ ∀ x, run δ x w ≠ q := by
  have ps : 0 < s := by
    have := F.positive
    by_cases h : s = 0
    · subst s; rw [Nat.mul_zero] at root; omega
    omega
  have done : ∀ v : List A, pre δ P q v = 0 → pre δ D q v = 0 →
      ∀ x, run δ x (p ++ v) ≠ q := by
    intro v a b x
    rw [run_app]
    rcases F.project x with y|y
    · exact (pre_zero ..).mp a _ y
    · exact (pre_zero ..).mp b _ y
  obtain ⟨b,hb,minb⟩ := F.minimum reach
  obtain ⟨v,lv,sp,sd⟩ := F.from_seed hb
  have bm : b ≤ D.length := sd ▸ pre_le δ D q v
  have lp := F.plen
  by_cases h0 : b = 0
  · refine ⟨p++v,?_,done v sp (sd.trans h0)⟩
    rw [List.length_append,Nat.add_mul]
    omega
  have pos : 0 < b := by omega
  obtain ⟨⟨u,lu,h⟩,w,lw,ep,ge⟩ := F.gates minb pos reach sync
  obtain ⟨z,lz,zp,zd,_⟩ := F.shrink u v lu b sd pos sp h
  let X := {a : List A // pre δ P q a = 0}
  let size := fun a : X => pre δ D q a.val
  let cost := fun a : X => a.val.length
  let z₀ : X := ⟨z,zp⟩
  have advance : ∀ x : X, 0 < size x → size x < b →
      ∃ y : X, cost y ≤ cost x + 3 * Q.length ∧ size y < size x ∧
        size x * (b - size x) ≤ D.length * (size x - size y) := by
    intro x hp lt
    have gap := Nat.mul_lt_mul_of_pos_right lt ep
    obtain ⟨v',lv',vp',vd',gain⟩ := F.shrink w x.val lw (size x) rfl hp x.property
      (Nat.lt_of_lt_of_le gap ge)
    have aux : b - size x ≤ entry δ D P (w++p) - size x * exits δ P P (w++p) := by
      have i := Nat.mul_le_mul_left (b-size x)
        (show 1 ≤ exits δ P P (w++p) from ep)
      rw [Nat.mul_one,Nat.sub_mul] at i
      omega
    exact ⟨⟨v',vp'⟩,lv',vd',Nat.le_trans (Nat.mul_le_mul_left _ aux) gain⟩
  obtain ⟨y,sy,cy⟩ := finish ps root bm size cost advance z₀ zd
  refine ⟨p++y.val,?_,done y.val y.property sy⟩
  change y.val.length ≤ z.length + 6*s*(3*Q.length) at cy
  rw [List.length_append,Nat.add_mul, Nat.mul_assoc 18]
  rw [Nat.mul_assoc,Nat.mul_left_comm s 3] at cy
  omega

end Frame
end Avoidance
