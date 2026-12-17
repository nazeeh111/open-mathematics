import Prophet58.VirtualEmbed
import Prophet58.VirtualStatic
import Prophet58.VirtualSpread

/-! The virtual excess is within the square root of the effective
size of the deficit, uniformly in the ratio of the two budgets. -/
namespace Prophet58.Virtual
noncomputable section
open Real Set

variable {k m : ℕ} {a D d : ℝ} {R S : Functional}

theorem compatible (k m : ℕ) :
    Units ((k:ℝ)+m+3) (k+1:ℝ) (rate k m) (Prophet58.scale k m) := by
  have w := rate_bounds k m
  have en : ((k:ℝ)+m+3)*rate k m=k+1 := by
    unfold rate
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨by positivity,by positivity,w.1,w.2,?_,en,?_⟩
  · unfold Prophet58.scale; positivity
  · unfold Prophet58.scale
    rw [sq_sqrt (by positivity),div_eq_iff (by positivity)]
    linarith only [congrArg (fun x : ℝ => ((k:ℝ)+1)*x) en]

theorem bound_plan (s : Units ((k:ℝ)+m+3) (k+1:ℝ) a D)
    (h : 4 ≤ D) (p : Plan (k+m+3) (k+1) R S) (b : Below k m (R+S))
    (hd : S (fun x => x) ≤ D/2) :
    1-(S (fun x => x)+√D)/(k+1:ℝ) ≤ val (k+1) (k+m+3) := by
  have v := total_mass p.mass.1 p.mass.2
  have price : (R+S) (sq a) ≤ a*(1-a) :=
    (b _ (sq_test a)).trans (variance_beta s.mean ⟨s.ha.le,s.hu.le⟩)
  have pos : 0 ≤ 1-(S (fun x => x)+√D)/(k+1:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ s.hk,one_mul]
    linarith only [s.sq_le,hd,(s.range h).2,mul_nonneg s.hd.le (show 0 ≤ D-1 by linarith only [h])]
  apply p.guarantee (by omega) (by omega)
  intro u hu
  exact (mul_le_mul_of_nonneg_left (b.layers v hu) pos).trans
    (live_level s h p.mass.1 p.mass.2 price (b.mean v) hd hu.1)

theorem bound_record (s : Units ((k:ℝ)+m+3) (k+1:ℝ) a D)
    (e : d ∈ records k m) :
    ((k:ℝ)+1)*(1-val (k+1) (k+m+3)) ≤ d+√D := by
  obtain ⟨R,S,p,b,rfl⟩ := e
  rcases le_total D 4 with l|l
  · have u : D/2 ≤ √D := by
      apply le_sqrt_of_sq_le
      linarith only [mul_le_mul_of_nonneg_left l s.hd.le]
    exact (static s).trans (u.trans (le_add_of_nonneg_left p.past_nonneg))
  rcases le_total (S (fun x => x)) (D/2) with h|h
  · have w := bound_plan s l p b h
    rw [sub_le_comm,le_div_iff₀ s.hk] at w
    rw [mul_comm]
    exact w
  · exact (static s).trans (h.trans (le_add_of_nonneg_right (sqrt_nonneg _)))

theorem upper (s : Units ((k:ℝ)+m+3) (k+1:ℝ) a D) :
    ((k:ℝ)+1)*(1-val (k+1) (k+m+3)) ≤ minimum k m+√D := by
  rw [← sub_le_iff_le_add]
  exact le_csInf ⟨_,cost_record k m⟩
    (fun _ e => sub_le_iff_le_add.mpr (bound_record s e))

theorem nonnegative (k m : ℕ) : 0 ≤ minimum k m := by
  apply le_csInf ⟨_,cost_record k m⟩
  rintro _ ⟨_,_,p,_,rfl⟩
  exact p.past_nonneg

theorem comparison (k m : ℕ) :
    let D := Prophet58.scale k m
    let C := ((k:ℝ)+1)*(1-val (k+1) (k+m+3))
    0 ≤ minimum k m ∧ minimum k m ≤ C ∧ C ≤ min (D/2) (minimum k m + √D) :=
  ⟨nonnegative k m,lower k m,
   le_min (static (compatible k m)) (upper (compatible k m))⟩

end
end Prophet58.Virtual
