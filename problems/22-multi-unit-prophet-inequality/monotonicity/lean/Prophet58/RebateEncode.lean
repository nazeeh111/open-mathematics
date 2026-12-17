import Prophet58.RebateDual
import Prophet58.RebateChain

/-! Soundness of the integer cost calculation at a single vertex. -/
namespace Prophet58.Rebate
noncomputable section
open Pair hiding diff
open Strip (convex diff frac frac_nn frac_le chord through knot interp_at interp_shift weighted evalTime conv_time temporal)

def sample (a : Slice) (j i : ℕ) := (atNode a j i:ℝ)/unit
def length (g : ℕ) := 16*(g:ℝ)/scale
def stepSize (n : ℕ) := (n:ℝ)/unit
def witness (a : Slice) (j i g p : ℕ) : ℝ :=
  (excess a j i g p:ℝ)/(unit*scale:ℝ)

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]
theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

variable {i j p g : ℕ} {a b : Slice}

theorem length_nn (g : ℕ) : 0 ≤ length g := by
  have := scale_pos
  unfold length
  positivity

theorem length_le (h : g ≤ scale) : length g ≤ 16 := by
  rw [length,div_le_iff₀ scale_pos]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)

theorem rise_eq (hg : g ≤ scale) : 16-length g = (rise g:ℝ)/scale := by
  have := scale_pos
  rw [length,rise,Nat.cast_mul,Nat.cast_sub hg]
  norm_num [H]
  field_simp
  ring

theorem whole_eq (hg : g ≤ scale) : ⌊16-length g⌋₊ = whole g := by
  rw [rise_eq hg,Nat.floor_div_natCast,Nat.floor_natCast,whole]

theorem part_eq (hg : g ≤ scale) : frac (16-length g) = (part g:ℝ)/scale := by
  have e : (part g:ℝ)+scale*(whole g:ℝ)=rise g := by
    exact_mod_cast Nat.mod_add_div (rise g) scale
  rw [frac,whole_eq hg,rise_eq hg,← e]
  have := scale_pos
  field_simp

theorem shift_formula (a : Slice) (j i : ℕ) (hg : g ≤ scale) :
    interp (sample a (j-1)) (i+(16-length g)) =
      (shifted a j i g:ℝ)/(unit*scale:ℝ) := by
  have e : part g ≤ scale := (Nat.mod_lt (rise g) (by decide : 0 < scale)).le
  have := scale_pos
  have := unit_pos
  rw [interp_shift _ _ (sub_nonneg.mpr (length_le hg)),whole_eq hg,part_eq hg,
    shifted,Nat.cast_add,Nat.cast_mul,Nat.cast_sub e,Nat.cast_mul]
  unfold sample
  field_simp
  ring

theorem excess_bound (a : Slice) (j i p : ℕ) (hg : g ≤ scale) :
    form (sample a (j-1)) (sample a j) i (length g) + stepSize p ≤
      witness a j i g p := by
  have e : shifted a j i g + H*g*atNode a j (i+1)+scale*p ≤
      excess a j i g p+(scale+H*g)*atNode a j i := by
    unfold excess
    omega
  have qe : (shifted a j i g:ℝ)+16*g*atNode a j (i+1)+scale*p ≤
      (excess a j i g p:ℝ)+(scale+16*g)*atNode a j i := by
    unfold H at e
    exact_mod_cast e
  rw [form,shift_formula a j i hg,diff]
  unfold length sample witness stepSize
  norm_num [scale,unit] at qe ⊢
  linarith only [qe]

theorem cost_test (h : dual a j i g p = true) :
    price (witness a j i g p) ≤ 120 * stepSize p := by
  rw [dual] at h
  simp only [decide_eq_true_eq] at h
  have e : (17:ℝ)*unit*scale*excess a j i g p + 32*(excess a j i g p:ℝ)^2 ≤
      4*120*unit*(scale:ℝ)^2*p := by
    unfold B at h
    exact_mod_cast h
  norm_num [price,witness,stepSize,scale,unit] at e ⊢
  linarith only [e]

theorem vertex {N α g' : ℝ} (hg : g ≤ scale) (hh : 0 ≤ g') (hl : g' ≤ length g)
    (hn : 120 ≤ N) (ha : 0 ≤ α)
    (h : dual a j i g p = true) (cv : convex (sample a (j-1)))
    (z : dual a j i 0 p = true) :
    α*form (sample a (j-1)) (sample a j) i g' ≤
      (1-α)*(120/N)*stepSize p + payment N α := by
  have h₁ := scale_pos
  have h₂ := unit_pos
  have cost (k : ℕ) (u : k ≤ scale) (v : dual a j i k p = true) :
      α*form (sample a (j-1)) (sample a j) i (length k) ≤
        (1-α)*(120/N)*stepSize p + payment N α :=
    discounted hn ha (by unfold stepSize; positivity) (by unfold witness; positivity)
      (excess_bound a j i p u) (cost_test v)
  have bound := short_jump (u := sample a j) cv i hh hl (length_le hg)
  apply (mul_le_mul_of_nonneg_left bound ha).trans
  rw [mul_max_of_nonneg _ _ ha]
  have e := cost 0 (Nat.zero_le _) z
  rw [show length 0 = 0 by simp [length]] at e
  exact max_le e (cost g hg h)

end
end Prophet58.Rebate
