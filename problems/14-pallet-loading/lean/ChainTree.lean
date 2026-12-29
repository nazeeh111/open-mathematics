import ChainComplete

/-!
# Equivalence with the original finite tree predicate

A tree from the geometry module permits any truncation of the count.
Restoring the full capacity of each node connects that predicate to the
executable verifier. The theorem assumes no length bound on programs.
-/
namespace PalletLoading.ChainRuns
open Chains

variable {W H a b n l : ℕ}

private theorem some_depth (t : Fin l → ℕ) : ∃ k, ExactDepth t k := by
  cases l with
  | zero => exact ⟨1,fun i => Fin.elim0 i,Or.inl rfl⟩
  | succ l =>
    obtain ⟨i,_,large⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    exact ⟨t i + 1,fun j => Nat.lt_succ_of_le (large j (Finset.mem_univ j)),Or.inr ⟨i,rfl⟩⟩

private theorem area_multiple {p : Lines.Box} (aligned : Grids.Aligned a b p) :
    a*b ∣ area p := by
  rcases aligned with ⟨x,y⟩|⟨x,y⟩
  · exact Nat.mul_dvd_mul x y
  · rw [Nat.mul_comm a b]
    exact Nat.mul_dvd_mul x y

/-- A whole-board grid is a zero-edge geometric chain. -/
private def whole (W H : ℕ) : Layout W H 0 where
  p := fun _ => 0
  q := fun _ => W
  z := fun _ => 0
  w := fun _ => H
  p_zero := rfl
  z_zero := rfl
  q_last := rfl
  w_last := rfl
  pm := monotone_const
  qm := monotone_const
  zm := monotone_const
  wm := monotone_const
  pq := fun _ => Nat.zero_le _
  zw := fun _ => Nat.zero_le _
  sign := fun i => Fin.elim0 i

private theorem whole_aligned (w : b ∣ W) (h : a ∣ H) :
    (whole W H).Divisibility a b := by
  constructor <;> intro i <;> simp [whole,w,h]

/-- Restore every grid and every child to full capacity while keeping the
original layout. The area of each aligned grid is an exact tile multiple. -/
theorem restore_capacity (ha : 0 < a) (hb : 0 < b) (tree : Tree a b W H n) :
    ∃ c k, n ≤ c ∧ Certified a b W H c k := by
  have tile := Nat.mul_pos ha hb
  induction tree with
  | empty => exact ⟨0,0,le_rfl,.empty⟩
  | @flat W H n aligned room =>
    have mult : a*b ∣ W*H := area_multiple aligned
    have div : (whole W H).Divisibility a b ∨ (whole W H).Divisibility b a := by
      rcases aligned with ⟨w,h⟩|⟨w,h⟩
      · exact Or.inr (whole_aligned w h)
      · exact Or.inl (whole_aligned w h)
    refine ⟨W*H/(a*b),1,(Nat.le_div_iff_mul_le tile).mpr room,
      .chain (whole W H) div (fun _ => 0) (fun _ => 0) (fun i => Fin.elim0 i)
        ⟨fun i => Fin.elim0 i,Or.inl rfl⟩ ?_⟩
    simp [Nat.div_mul_cancel mult]
  | @chain W H l n D aligned m _ room ih =>
    choose c t h using ih
    obtain ⟨k,depth⟩ := some_depth t
    let grids := ∑ j, area (D.grid j)
    have multiple : a*b ∣ grids :=
      Finset.dvd_sum fun j _ => area_multiple (D.aligned aligned j)
    have sums : (∑ i, m i)*(a*b) ≤ (∑ i, c i)*(a*b) :=
      Nat.mul_le_mul_right _ (Finset.sum_le_sum fun i _ => (h i).1)
    have parts : grids + (∑ i, area (D.gap i)) = W*H := D.partition_area
    let filled := grids + (∑ i, c i)*(a*b)
    have exact_area : filled / (a*b) * (a*b) = filled :=
      Nat.div_mul_cancel (dvd_add multiple (dvd_mul_left _ _))
    refine ⟨filled/(a*b),k,(Nat.le_div_iff_mul_le tile).mpr ?_,
      .chain D aligned c t (fun i => (h i).2) depth ?_⟩
    · unfold filled
      omega
    · rw [exact_area]
      unfold filled
      omega

/-- Arbitrary finite programs are complete exactly for the recursive chain
predicate of the geometry module. No conclusion is drawn about the size of
a shortest program, or about packings outside this class. -/
theorem verify_tree_iff {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) :
    (∃ program, verify A B a b n program = true) ↔
      Tree (a/a.gcd b) (b/a.gcd b) (A/a.gcd b) (B/a.gcd b) n := by
  rw [verify_iff hA hB ha hb hn none]
  constructor
  · rintro ⟨c,k,enough,p,_⟩
    exact p.tree enough
  · intro tree
    have hg := Nat.gcd_pos_of_pos_left b ha
    have ax := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
    have ay := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
    obtain ⟨c,k,enough,p⟩ := restore_capacity ax ay tree
    exact ⟨c,k,enough,p,fun _ eq => by contradiction⟩

#print axioms restore_capacity
#print axioms verify_tree_iff

end PalletLoading.ChainRuns
