import Ticket.Mesh

/-! Quantile block averages from any eligible law. The averaged observations
have the same mean, and their optimal online value can only fall. -/
namespace Prophet58.Ticket
noncomputable section
open Set MeasureTheory Threshold Filter
set_option maxHeartbeats 1000000
variable (L : Law)

theorem j_mono : Monotone (integrated L) := by
  intro u v h
  exact integral_mono (part_int L u) (part_int L v)
    (fun _ => min_le_min (max_le_max h le_rfl) le_rfl)

theorem j_zero : integrated L 0 = 0 := by
  have h : portion L 0 = fun _ => 0 := by
    funext z
    simp [portion,min_eq_left (freq_range L z).1]
  rw [integrated,h,integral_zero]

theorem j_chord {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : t ∈ unit) :
    (1-t)*integrated L u + t*integrated L v ≤ integrated L ((1-t)*u+t*v) := by
  have a := sub_nonneg.mpr ht.2
  have b := ht.1
  have f := (part_int L u).const_mul (1-t)
  have g := (part_int L v).const_mul t
  rw [integrated,integrated,← integral_const_mul,← integral_const_mul,← integral_add f g]
  apply integral_mono (f.add g) (part_int L _)
  intro z
  simp only [Pi.add_apply,portion,max_eq_left hu,max_eq_left hv]
  apply le_min
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) a)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) b)).trans (le_max_left _ _)
  exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) a)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) b)).trans_eq (by ring)

def atom (n i : ℕ) := ((n:ℝ)+1)*(integrated L (x n (i+1))-integrated L (x n i))

theorem atom_nn (n i : ℕ) : 0 ≤ atom L n i :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (j_mono L (x_mono n (Nat.le_succ i))))

theorem atom_mono (n : ℕ) : Antitone (atom L n) := by
  apply antitone_nat_of_succ_le
  intro i
  have z := j_chord L (u:=x n i) (v:=x n (i+2)) (t:=1/2)
    (by unfold x; positivity) (by unfold x; positivity) ⟨by norm_num,by norm_num⟩
  rw [show (1-1/2)*x n i + 1/2*x n (i+2) = x n (i+1) by unfold x;push_cast;ring] at z
  unfold atom
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [z]

theorem sum_atom (n r : ℕ) : (∑ i ∈ Finset.range r, atom L n i) =
    ((n:ℝ)+1)*integrated L (x n r) := by
  induction r with
  | zero => simp [x,j_zero]
  | succ i ih =>
    rw [Finset.sum_range_succ,ih,atom]
    ring

theorem x_last (n : ℕ) : x n (n+1) = 1 := by
  rw [x,Nat.cast_succ,div_self (by positivity)]

def sample (n : ℕ) : Sample where
  atoms := atom L n
  nonneg := atom_nn L n
  sorted := atom_mono L n
  size := n+1
  nonempty := Nat.succ_pos _
  positive := by
    rw [sum_atom,x_last,part_top,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]
    exact L.positive

theorem block_total (n i : ℕ) : (sample L n).total i / (sample L n).size =
    integrated L (x n i) := by
  change (∑ j ∈ Finset.range i, atom L n j) / (↑(n+1:ℕ):ℝ) = _
  rw [sum_atom,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]

theorem mean_eq (n : ℕ) : mean (sample L n).law = mean L := by
  rw [Sample.mean_eq,block_total]
  change integrated L (x n (n+1)) = _
  rw [x_last,part_top]

theorem at_node (n i : ℕ) (h : i ≤ n+1) :
    integrated L (x n i) ≤ integrated (sample L n).law (x n i) := by
  rw [← block_total]
  apply Sample.initial_segment _ h
  change (i:ℝ)/(↑(n+1:ℕ):ℝ) ≤ x n i
  rw [Nat.cast_succ,x]

theorem online_le (n i j : ℕ) :
    online (sample L n).law i j ≤ online L i j := by
  induction i generalizing j with
  | zero => exact le_rfl
  | succ i ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      obtain ⟨r,hr,e⟩ := (sample L n).bellman i j
      rw [e,block_total]
      change integrated L (x n r) + mix ((r:ℝ)/↑(n+1:ℕ)) _ _ ≤ _
      rw [Nat.cast_succ]
      have h := x_range n (i:=r) hr
      have u := (Threshold.rows L (i+1) (j+1)).2.2 i (Nat.lt_succ_self _) j (Nat.lt_succ_self _) _ h
      rw [line,le_sub_iff_add_le] at u
      exact (add_le_add le_rfl (mix_mono h.1 h.2 (ih j) (ih (j+1)))).trans u

end
end Prophet58.Ticket
