import GTZ.Boxes

namespace GTZ

/-- Outside every terminal box, the inactive coordinates of any support
passing its active score tests have total squared mass at least 1/400². -/
theorem away {p : Vector20} (hc : Coordinates p) (hn : ¬ ∃ s : Shape, s.contains p)
    (s : Shape) (hs : ∀ i, s.active i = true → scoreAt (squares p) i ≤ 0) :
    1 ≤ 160000 * (∑ i : Index, if s.active i then (0 : ℝ) else p i ^ 2) := by
  by_contra! h
  let f (i : Index) := if s.active i then (0 : ℝ) else p i ^ 2
  have hf (i : Index) : 0 ≤ f i := by
    unfold f
    split
    · exact le_rfl
    · exact sq_nonneg _
  have small (i : Index) (hi : s.active i ≠ true) : p i ^ 2 ≤ (1/400 : ℝ)^2 := by
    have b : f i ≤ ∑ j, f j := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
    change 160000 * (∑ j, f j) < 1 at h
    rw [show f i = p i ^ 2 from if_neg hi] at b
    linarith only [b, h]
  let z := s.align.act p
  have he : ∀ i, |z i| = |p (s.align.e i)| := s.align.magnitude p
  have test : ActiveTest s.reference (squares z) (1/400) := by
    refine ⟨?_, fun i => sq_nonneg _, ?_, ?_⟩
    · have hz : z 0 = 1 := (s.align.valid p hc).one
      rw [squares, hz, one_pow]
    · intro i hi
      have ha : s.active (s.align.e i) ≠ true := fun h' => (s.aligned i).mp h' hi
      exact sq_le_sq.mpr ((he i).le.trans (sq_le_sq.mp (small _ ha)))
    · intro i hi
      exact (transfer_scores s.align.e s.align.coeff he i).le.trans
        (hs _ ((s.aligned i).mpr hi))
  obtain ⟨pat, _, P, N, hp, hm⟩ := support_info s.valid
  apply hn
  refine ⟨s, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := s.align.e.surjective j
  split
  · rename_i ha
    have hi := (s.aligned i).mp ha
    have lb : (225 : ℝ) ≤ s.reference i := by exact_mod_cast (pat.2.2.1 i hi).1
    have cl := (abs_le.mp (local_linear hp hm pat.1 test i hi)).1
    have big : (3/5 : ℝ)^2 < squares z i := by linarith only [lb, cl]
    exact ((le_abs_self _).trans_lt (sq_lt_sq.mp big)).trans_eq (he i)
  · rename_i ha
    exact (sq_le_sq.mp (small _ ha)).trans_eq (abs_of_nonneg (by norm_num))

end GTZ
