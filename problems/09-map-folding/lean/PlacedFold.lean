import PairCalibration

namespace Morgan.Comb
open Stack Sweep Arches ThreeRows.Rectangles

variable {P : Pages} {w : Ranks} {v : Strip} {m : Sheet} {i j p : Nat}

theorem seam_avoid {u t : Wall} (a : u.ok) (b : t.ok) (e : u = t ∨ Distinct u t) :
    Apart (layer u 0) (layer u 1) (layer t 0) (layer t 1) := by
  unfold Wall.ok at a b
  rcases e with rfl|e
  · cases z : u.page <;> simp [layer,z,Apart,inside]
  unfold Distinct Wall.wrap Wall.before at e
  cases z : u.page <;> cases x : t.page <;> simp [layer,z,x,Apart,inside] <;> omega

theorem unordered (w : Ranks) (a b c d : Point) (x y : Bool)
    (h : Apart (drawing w a) (drawing w b) (drawing w c) (drawing w d)) :
    Apart (drawing w (early a b x)) (drawing w (late a b x))
      (drawing w (early c d y)) (drawing w (late c d y)) := by
  unfold Apart inside at h
  cases x <;> cases y <;> simp only [early,late,Bool.false_eq_true,if_false,if_true,Apart,inside] <;>
    omega

theorem untangled (g : Agrees m v) (h : Done (script v) w P)
    {a b x z q} (ab : Edge m a b p) (xz : Edge m x z q) (pe : p = q) :
    Apart (drawing w a) (drawing w b) (drawing w x) (drawing w z) := by
  cases ab with
  | @down r i hr hi =>
    rw [g.rows] at hr
    rw [g.cols] at hi
    have e : r = 0 := by omega
    subst r
    cases xz with
    | @down s j hs hj =>
      rw [g.rows] at hs
      rw [g.cols] at hj
      have f : s = 0 := by omega
      subst s
      apply unordered
      have a := present (v := v) (i := i+1) (by omega) hi
      have b := present (v := v) (i := j+1) (by omega) hj
      apply seam_avoid (h.clean.ok a) (h.clean.ok b)
      by_cases eq : i = j
      · subst j; exact .inl rfl
      exact .inr (h.clean.distinct a b (by omega))
    | @across s j => omega
  | @across r i _ hi =>
    rw [g.cols] at hi
    cases xz with
    | @across s j _ hj =>
      rw [g.cols] at hj
      apply unordered
      have eq : parity v w i = parity v w j := by
        have t : i%2 = j%2 := by omega
        rw [parity_formula h (Nat.lt_trans (Nat.lt_succ_self _) hi),
            parity_formula h (Nat.lt_trans (Nat.lt_succ_self _) hj),t]
      have a : onPage P (parity v w i) (layer (w (i+1)) r) (layer (w (i+2)) r) :=
        (compare h hi).edge _
      rw [eq] at a
      exact swap_page (P := P) (p := parity v w j) h.clean.plane a ((compare h hj).edge _)
    | @down => omega

theorem folded (g : Agrees m v) (h : Done (script v) w P) : Foldable m :=
  Raw.fold (w := drawing w) (flip := needsFlip m w 0)
    ⟨fun _ _ => same_rank g h,direct g h,fun l r => untangled g h l r rfl⟩

theorem physical {o : Disk.Outline} (g : Agrees m v)
    (c : Cover o (script v)) (a : Accept o 0 o.size 0) : Foldable m := by
  obtain ⟨w,P,d⟩ := realize c (once g.nonempty) (signed v) a
  exact folded g d

#print axioms physical
end Morgan.Comb
