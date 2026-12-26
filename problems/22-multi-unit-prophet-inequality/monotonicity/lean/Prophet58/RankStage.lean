import Prophet58.RankPay

/-! Conditional scores for a real selection, real rejection or deletion.
A rejection at the entrance to the forced suffix earns the entire
remaining forced score if it becomes the marked rejection. -/
namespace Prophet58.Rank
noncomputable section
open Finset
variable {M j b : ℕ} {y w z p d r cap : ℝ} {s t : Tree} {v : Vec}

theorem avg_inc (t : Tree) (F G : Bits → ℝ) (x : ℝ) :
    avg t (fun l => F l + x*G l) = avg t F + x * avg t G := by
  simpa only [add_zero] using avg_shift t F G x 0

theorem take_score (hm : 2 ≤ M) (a : Legal M cap (b+1) w t)
    (hv : State M (b+1) w v) (q : ℝ) (A : Test) (j : ℕ) :
    avg t (fun u => fee M q A (j+1) (b+1) (true::u)
        (posterior M t (b+1) w v u)) =
      projected M q A j (b+1) w v t +
        w*price q A (j+1) b true + (M-w)*price q A (j+1) (b+1) true := by
  let F := fun u => fee M q A j (b+1) u (posterior M t (b+1) w v u)
  let G := fun u => mass (b+1) (posterior M t (b+1) w v u)
  trans avg t (fun u => F u +
    (price q A (j+1) b true-price q A (j+1) (b+1) true)*G u +
    (M:ℝ)*price q A (j+1) (b+1) true)
  · apply avg_equal a
    intro u h
    rw [fee_take hv.size,total hm a hv h]
  have e : avg t G = w := future_mean hm a (by omega) hv
  rw [avg_shift,e]
  change avg t F + _ + _ = avg t F + _ + _
  ring

theorem old_after (h : State M (b+1) y v) (a : Rule M y p w z d r) :
    prior M (b+1) (put b d (mult (down p r) v)) = M-z-d := by
  trans prior M (b+1) (mult (down p r) v)
  · refine sum_congr rfl (fun i hi => ?_)
    have := (mem_Ico.mp hi).1
    simp only [put,if_neg (by omega : i ≠ b),add_zero]
  have e : prior M (b+1) (mult (down p r) v) =
      down p r*prior M (b+1) v := by simp only [prior,mult,mul_sum]
  rw [e,h.prior_eq,mul_comm,a.rj]

theorem pass_score (hm : 2 ≤ M) (a : Legal M cap b z t)
    (h : State M (b+1) y v) (g : Rule M y p w z d r)
    (q : ℝ) (A : Test) (j : ℕ) :
    let u := put b d (mult (down p r) v)
    avg t (fun l => fee M q A (j+1) (b+1) (false::l) (posterior M t b z u l)) =
      projected M q A (j+1) b z u t +
        (M-z-d)*price q A (j+1) (b+1) false +
        (if b=0 then 0 else z)*price q A (j+1) b false := by
  intro u
  let F := fun l => fee M q A (j+1) b l (posterior M t b z u l)
  let G := fun l => prior M (b+1) (posterior M t b z u l)
  let H := fun l => mass b (posterior M t b z u l)
  have e : avg t G = M-z-d :=
    (prior_mean hm a (by omega : b ≤ b+1) (by omega) u).trans (old_after h g)
  have f : avg t H = if b=0 then 0 else z := by
    by_cases b0 : b=0
    · subst b
      simp [H,mass,avg_const]
    rw [if_neg b0]
    exact future_mean hm a (by omega) (h.right g)
  trans avg t (fun l => F l+price q A (j+1) (b+1) false*G l+
      price q A (j+1) b false*H l)
  · apply avg_equal a
    exact fun l _ => fee_pass h.size q A j l _
  rw [avg_inc,avg_inc,e,f]
  change avg t F + _ + _ = avg t F + _ + _
  ring

end
end Prophet58.Rank
