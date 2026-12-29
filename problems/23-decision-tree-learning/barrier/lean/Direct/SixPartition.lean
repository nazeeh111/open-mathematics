import Direct.SixPrice

/-!
# Optimality of the partition for every common bit bias

A partition is an arbitrary list covering every word exactly once by
monochromatic intervals. The value is a sum, weighted by the Bernoulli
probability of each interval, of the number of its prescribed bits.
-/

open Finset
namespace Direct.Six
noncomputable section
set_option maxHeartbeats 1300000

def boxPrice (p : ℝ) (c : Cell) := total p c.1 c.2

theorem sum_boxes (p : ℝ) (L : List Cell) :
    (L.map (boxPrice p)).sum =
      ∑ x : Word, ((L.filter (fun c => contains c x)).length : ℝ) * atWord p x := by
  induction L with
  | nil => simp
  | cons c tail ih =>
    simp only [List.map_cons,List.sum_cons,ih,boxPrice,total,points,sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : c.1 ⊆ x ∧ x ⊆ c.2
    · simp [List.filter_cons,contains,h,add_mul,add_comm]
    simp [List.filter_cons,contains,h]

theorem cover_price (p : ℝ) {L : List Cell} (ok : Partition L) :
    (L.map (boxPrice p)).sum = total p ∅ univ := by
  rw [sum_boxes]
  have whole : points ∅ univ = univ := by
    ext x
    simp [member]
  simp [total,whole,ok.2]

theorem below_cost {p : ℝ} (pos : 0 ≤ p) (one : p ≤ 1)
    {L : List Cell} (valid : L.all mono = true) :
    (L.map (boxPrice p)).sum ≤ p*(1-p)*cost p L := by
  induction L with
  | nil => simp [cost]
  | cons c tail ih =>
    obtain ⟨⟨sub,e⟩,ok⟩ := (show (c.1 ⊆ c.2 ∧ gate c.1 = gate c.2) ∧
        tail.all mono = true from by simpa [mono] using valid)
    rw [List.map_cons,List.sum_cons,charge_cons,mul_add]
    exact add_le_add (lower_cell pos one c.1 c.2 sub e) (ih ok)

theorem sharp_cost (p : ℝ) (L : List Cell) (ok : ∀ c ∈ L, c ∈ cells) :
    (L.map (boxPrice p)).sum = p*(1-p)*cost p L := by
  induction L with
  | nil => simp [cost]
  | cons c tail ih =>
    have hc := ok c List.mem_cons_self
    obtain ⟨sub,e⟩ := (show c.1 ⊆ c.2 ∧ gate c.1 = gate c.2 from by
      simpa [mono] using (List.all_eq_true.mp partition.1 c hc))
    have c0 := (tight c hc).1
    have c1 := (tight c hc).2
    rw [List.map_cons,List.sum_cons,charge_cons,mul_add,
      ih (fun d hd => ok d (List.mem_cons_of_mem c hd))]
    congr 1
    have charge := cell_charge p c.1 c.2 sub e
    rw [Prod.mk.eta] at charge
    unfold boxPrice
    rw [charge]
    cases val : gate c.1 with
    | true => norm_num [c1 val]
    | false => norm_num [c0 val]

def optimum (p : ℝ) := 3 + 3*(p*(1-p)) + 6*(p*(1-p))^2

theorem cells_cost (p : ℝ) : cost p cells = optimum p := by
  unfold cost
  rw [cell_shape]
  norm_num [List.map,List.sum,bill,weight,optimum]
  ring

theorem full_price (p : ℝ) : total p ∅ univ = p*(1-p)*optimum p := by
  rw [← cover_price p partition,sharp_cost p cells (fun _ h => h),cells_cost]

theorem partition_bound {p : ℝ} (pos : 0 < p) (one : p < 1)
    {L : List Cell} (ok : Partition L) : optimum p ≤ cost p L := by
  apply le_of_mul_le_mul_left _ (mul_pos pos (sub_pos.mpr one))
  rw [← full_price,← cover_price p ok]
  exact below_cost pos.le one.le ok.1

end
end Direct.Six
