import FrameCharts
import Moments

/-! Bounds on a coordinate of the inverse, with a possibly different
extension row in each coordinate. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}
variable {H : Sites n} {u v : Vec m}


def weight (a : ArrayR n m) (J : Sites n) (k : Fin n) : ℝ :=
  if h : Jᶜ.Nonempty then
    Jᶜ.sup' h (fun j => |ip (dual a (insert j J) k) (normal a J)|) else 0

theorem Stable.weight_spec (h : Stable a t) {J : Sites n} (hc : J.card + 1 = m) (k : Fin n) :
    ∃ j ∉ J, weight a J k = |ip (dual a (insert j J) k) (normal a J)| ∧
    ∀ l ∉ J, |ip (dual a (insert l J) k) (normal a J)| ≤ weight a J k := by
  have e : Jᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; have := h.size; omega)
  unfold weight
  rw [dif_pos e]
  obtain ⟨j,hj,eq⟩ := Jᶜ.exists_mem_eq_sup' e (fun j => |ip (dual a (insert j J) k) (normal a J)|)
  exact ⟨j,mem_compl.mp hj,eq,fun l hl => Finset.le_sup' (fun j => |ip (dual a (insert j J) k) (normal a J)|) (mem_compl.mpr hl)⟩

theorem Stable.weight_bounds (h : Stable a t) {J : Sites n} (hc : J.card + 1 = m)
    {k : Fin n} (hk : k ∈ J) : 0 ≤ weight a J k ∧ weight a J k ^ 2 ≤ t⁻¹ := by
  obtain ⟨j,hj,e,_⟩ := h.weight_spec hc k
  rw [e,sq_abs]
  have hb : (insert j J).card = m := by rw [card_insert_of_not_mem hj,hc]
  have he := h.restrict_coeff hb {k}
    (singleton_subset_iff.mpr (mem_insert_of_mem hk)) (normal a J)
  rw [sum_singleton,(normal_ok a (show J.card < m by omega)).2,mul_one] at he
  exact ⟨abs_nonneg _,he⟩

theorem Stable.at_pair (h : Stable a t) (hc : H.card + 2 = m) (hi : i ∉ H) (k : Fin n) :
    ∃ j, Pair H i j ∧ weight a (insert i H) k =
      |ip (dual a (block H i j) k) (normal a (insert i H))| ∧ ∀ l, Pair H i l →
        |ip (dual a (block H i l) k) (normal a (insert i H))| ≤ weight a (insert i H) k := by
  have he : (insert i H).card + 1 = m := by rw [card_insert_of_not_mem hi]; omega
  obtain ⟨j,hj,e,p⟩ := h.weight_spec he k
  refine ⟨j,⟨hi,fun hl => hj (mem_insert_of_mem hl),fun hn => hj (mem_insert.mpr (Or.inl hn.symm))⟩,
    ?_,?_⟩
  · rw [block,insert_comm]; exact e
  · intro l h'
    rw [block,insert_comm]
    exact p l (fun he => (mem_insert.mp he).elim h'.ne.symm h'.right)

theorem unit_ip {x z : Vec m} (hx : sq x = 1) (hz : sq z = 1) : |ip x z| ≤ 1 := by
  have h := ip_sq x z
  rw [hx,hz,one_mul] at h
  exact abs_le_of_sq_le_sq (show ip x z ^ 2 ≤ (1:ℝ)^2 by simpa using h) zero_le_one

theorem Stable.near_pair (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) (hi : i ∈ windowSet a H u v 1)
    (hj : j ∈ windowSet a H u v 2) (hn : i ≠ j)
    {x : Vec m} (hx : Null a H x) (he : sq x = 1) {k : Fin n} (hk : k ∈ H) :
    |ip (dual a (block H i j) k) x| ≤ |height a H u i k| +
       2 * Line.dev (windowSet a H u v 2) (slope a u v) (height a H u) i k := by
  have p : Pair H i j := ⟨(window_ok hi).1,(window_ok hj).1,hn⟩
  have hi' := window_sub a H u v (by norm_num : (1:ℝ) ≤ 2) hi
  have hu := h.window_nonzero hc b hi
  have hv := h.window_nonzero hc b hj
  obtain ⟨c,d,_,e1,e2,e3⟩ := h.solve_pair hc p b hx hu hv
  have eq : d * (slope a u v j - slope a u v i) = ip x v - ip x u * slope a u v i := by
    rw [← e1,← e2]
    ring
  have ed : |d| * |slope a u v j - slope a u v i| ≤ 2 := by
    rw [← abs_mul,eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have eh := mul_le_mul (unit_ip he b.unitL) (h.window_bound hc b hi)
      (abs_nonneg _) (by norm_num)
    linarith only [eh,unit_ip he b.unitR]
  have e : ip (dual a (block H i j) k) x =
      ip x u * height a H u i k + d * (height a H u j k - height a H u i k) := by
    rw [e3 _ hk,← e1]; ring
  have hc' := (h.chart hc b (le_refl (2:ℝ))).1
  have dev := Line.dev_bound hc' (height a H u) hi' hj hn k
  have pos := abs_pos.mpr (sub_ne_zero.mpr (h.difference hc p b hu hv).1.symm)
  have fd := (div_le_iff₀ pos).mp dev
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (unit_ip he b.unitL)
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left fd (abs_nonneg _)).trans ?_
    rw [mul_comm _ |slope a u v j - slope a u v i|,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ed (Line.dev_nn _ _ hi' k)

end CriticalFrames.Geometry
end
