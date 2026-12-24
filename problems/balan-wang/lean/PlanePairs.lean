import Duals

/-! Algebra of the two coordinates in a plane orthogonal to fixed rows. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}
variable {H : Sites n} {u v : Vec m}

def slope (a : ArrayR n m) (u v : Vec m) (i : Fin n) : ℝ := ip (a i) v / ip (a i) u

def height (a : ArrayR n m) (H : Sites n) (u : Vec m) (i k : Fin n) : ℝ :=
  -ip (a i) (dual a H k) / ip (a i) u

def block (H : Sites n) (i j : Fin n) := insert i (insert j H)

structure Pair (H : Sites n) (i j : Fin n) : Prop where
  left : i ∉ H
  right : j ∉ H
  ne : i ≠ j

theorem Pair.swap (h : Pair H i j) : Pair H j i := ⟨h.right,h.left,h.ne.symm⟩

theorem Pair.card (h : Pair H i j) : (block H i j).card = H.card + 2 := by
  have hi : i ∉ insert j H := fun h' => (mem_insert.mp h').elim h.ne h.left
  unfold block
  rw [card_insert_of_not_mem hi,card_insert_of_not_mem h.right]

theorem Pair.split (h : Pair H i j) (f : Fin n → ℝ) :
    (∑ k ∈ block H i j, f k) = f i + (f j + ∑ k ∈ H, f k) := by
  have hi : i ∉ insert j H := fun h' => (mem_insert.mp h').elim h.ne h.left
  unfold block
  rw [sum_insert hi,sum_insert h.right]

theorem Stable.restrict_coeff (h : Stable a t) (hc : S.card = m)
    (k : Sites n) (hk : k ⊆ S) (x : Vec m) :
    (∑ l ∈ k, ip (dual a S l) x ^ 2) ≤ t⁻¹ * sq x := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => sq_nonneg _)) ?_
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ h.pos).mpr (by rw [mul_comm]; exact h.coeff_bound hc x)

theorem Stable.on_null (h : Stable a t) (hc : H.card + 2 = m) (p : Pair H i j)
    {z : Vec m} (hz : Null a H z) (x : Vec m) :
    ip x z =
      ip (dual a (block H i j) i) x * ip (a i) z +
      ip (dual a (block H i j) j) x * ip (a j) z := by
  conv_lhs => rw [h.coefficients (p.card.trans hc) x]
  simp only [sum_ip,smul_ip]
  rw [p.split,sum_eq_zero (fun k hk => by rw [hz k hk,mul_zero]),add_zero]

theorem Stable.on_fixed (h : Stable a t) (hc : H.card + 2 = m) (p : Pair H i j)
    {x : Vec m} (hx : Null a H x) {k : Fin n} (hk : k ∈ H) :
    ip (dual a (block H i j) k) x =
      ip (dual a (block H i j) i) x * -ip (a i) (dual a H k) +
      ip (dual a (block H i j) j) x * -ip (a j) (dual a H k) := by
  have e := dual_null a k hx hk
  rw [ip_comm] at e
  conv_lhs at e => rw [h.coefficients (p.card.trans hc) x]
  simp only [sum_ip,smul_ip] at e
  rw [p.split,sum_eq_single_of_mem k hk] at e
  · rw [h.dual_ip (by omega) hk hk,if_pos rfl] at e
    linarith only [e]
  · intro l hl hn
    rw [h.dual_ip (by omega) hl hk,if_neg (Ne.symm hn),mul_zero]

/-- The two multipliers on the two free rows. The design of this interface
also covers the change to the reciprocal chart on the second row. -/
theorem Stable.solve_pair (h : Stable a t) (hc : H.card + 2 = m) (p : Pair H i j)
    (b : Plane a H u v) {x : Vec m} (hx : Null a H x)
    (hu : ip (a i) u ≠ 0) (hv : ip (a j) u ≠ 0) :
    ∃ c d : ℝ,
      c = ip (dual a (block H i j) i) x * ip (a i) u ∧
      c+d = ip x u ∧ c*slope a u v i + d*slope a u v j = ip x v ∧
      ∀ k ∈ H, ip (dual a (block H i j) k) x =
        c * height a H u i k + d * height a H u j k := by
  refine ⟨_, ip (dual a (block H i j) j) x * ip (a j) u, rfl,
    (h.on_null hc p b.left x).symm, ?_, ?_⟩
  · unfold slope
    rw [mul_assoc,mul_div_cancel₀ _ hu,mul_assoc _ (ip (a j) u),mul_div_cancel₀ _ hv]
    exact (h.on_null hc p b.right x).symm
  · intro k hk
    unfold height
    rw [mul_assoc,mul_div_cancel₀ _ hu,mul_assoc _ (ip (a j) u),mul_div_cancel₀ _ hv]
    exact h.on_fixed hc p hx hk

theorem Stable.solve_mixed (h : Stable a t) (hc : H.card + 2 = m) (p : Pair H i j)
    (b : Plane a H u v) {x : Vec m} (hx : Null a H x)
    (hu : ip (a i) u ≠ 0) (hv : ip (a j) v ≠ 0) :
    ∃ c d : ℝ, c+d*slope a v u j = ip x u ∧ c*slope a u v i + d = ip x v ∧
      ∀ k ∈ H, ip (dual a (block H i j) k) x =
        c * height a H u i k + d * height a H v j k := by
  refine ⟨ip (dual a (block H i j) i) x * ip (a i) u,
    ip (dual a (block H i j) j) x * ip (a j) v,?_,?_,?_⟩
  · unfold slope
    rw [mul_assoc _ (ip (a j) v),mul_div_cancel₀ _ hv]
    exact (h.on_null hc p b.left x).symm
  · unfold slope
    rw [mul_assoc,mul_div_cancel₀ _ hu]
    exact (h.on_null hc p b.right x).symm
  · intro k hk
    unfold height
    rw [mul_assoc,mul_div_cancel₀ _ hu,mul_assoc _ (ip (a j) v),mul_div_cancel₀ _ hv]
    exact h.on_fixed hc p hx hk

theorem Stable.difference (h : Stable a t) (hc : H.card + 2 = m) (p : Pair H i j)
    (b : Plane a H u v) (hu : ip (a i) u ≠ 0) (hv : ip (a j) u ≠ 0) :
    slope a u v i ≠ slope a u v j ∧
      ∀ k ∈ H, height a H u j k - height a H u i k =
        ip (dual a (block H i j) k) v * (slope a u v j - slope a u v i) := by
  obtain ⟨c,d,_,e1,e2,e3⟩ := h.solve_pair hc p b b.right hu hv
  have e4 : ip v v = 1 := b.unitR
  rw [ip_comm,b.perp] at e1
  rw [e4] at e2
  have hd : d * (slope a u v j - slope a u v i) = 1 := by
    linarith only [e2,congrArg (fun r => r * slope a u v i) e1]
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at hd
    norm_num at hd
  · intro k hk
    rw [e3 k hk]
    have e : c = -d := by linarith only [e1]
    rw [e]
    calc
      _ = (height a H u j k - height a H u i k) *
            (d * (slope a u v j - slope a u v i)) := by rw [hd,mul_one]
      _ = _ := by ring

end CriticalFrames.Geometry
end
