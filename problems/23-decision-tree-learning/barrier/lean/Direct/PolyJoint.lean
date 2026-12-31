import Direct.PolyTrade

/-! Simultaneous certificates at a maximum of the absolute product.
All polynomials may use the same variables. -/

open Finset Direct.PolyFlip
noncomputable section
namespace Direct.PolySign

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {P : J → (I → Bool) → ℝ} {d : ℕ} {x : I → Bool} {T : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem normal_degree {p : (I → Bool) → ℝ} (hp : DegreeLE d p) (x : I → Bool) :
    DegreeLE d (fun z => p z / p x) := by
  simpa only [div_eq_mul_inv, mul_comm] using degree_const_mul (p x)⁻¹ hp

theorem normal_change {a b : ℝ} (ne : a ≠ 0) (h : (0 < b) ≠ (0 < a)) :
    (0 < b / a) ≠ (0 < a / a) := by
  intro e
  have hb : 0 < b / a := e.mpr (by rw [div_self ne]; exact zero_lt_one)
  rcases div_pos_iff.mp hb with ⟨u, v⟩ | ⟨u, v⟩
  · exact h (propext (iff_of_true u v))
  · exact h (propext (iff_of_false (not_lt.mpr u.le) (not_lt.mpr v.le)))

/-- Every absolute product maximizer works at every positive threshold. -/
theorem joint_cost (hd : 1 ≤ d) (hp : ∀ j, DegreeLE d (P j))
    (nz : ∀ j, P j x ≠ 0)
    (peak : ∀ z, |∏ j, P j z| ≤ |∏ j, P j x|) (hT : 0 < T) :
    Protects (signs P) x (Fintype.card J * expense d (Fintype.card J * d) T) := by
  classical
  apply combine_signs
  intro j
  let D := Fintype.card J * d
  have hD : 1 ≤ D :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨j⟩) hd
  let p (k : J) (z : I → Bool) := P k z / P k x
  let q (z : I → Bool) := ∏ k ∈ univ.erase j, p k z
  have pn (k : J) : DegreeLE d (p k) := normal_degree (hp k) x
  have one (k : J) : p k x = 1 := div_self (nz k)
  have qx : q x = 1 := prod_eq_one fun k _ => one k
  have hq : DegreeLE D q := degree_mono
    (degree_prod (univ.erase j) p (fun k _ => pn k))
    (Nat.mul_le_mul_right _ (card_le_univ _))
  have eq (z) : p j z * q z = ∏ k, p k z :=
    mul_prod_erase univ (fun k => p k z) (mem_univ j)
  have hprod : DegreeLE D (fun z => p j z * q z) := by
    simp only [eq]
    simpa only [card_univ] using degree_prod univ p (fun k _ => pn k)
  have pos : 0 < |∏ k, P k x| := abs_pos.mpr
    (prod_ne_zero_iff.mpr fun k _ => nz k)
  have bnd (z) : |p j z * q z| ≤ 1 := by
    rw [eq]
    simp only [p, prod_div_distrib, abs_div]
    exact (div_le_one pos).mpr (peak z)
  obtain ⟨w, hw, cost, hit⟩ := factor_cost hd hD (pn j) hq hprod (one j) qx bnd hT
  exact ⟨w, hw, cost, fun z bad => hit z (normal_change (nz j) bad)⟩

/-- Pin any coordinates and choose a maximizing word in that face. The
certificate only charges changed bits, so fixed positions never pay. -/
theorem simultaneous (hd : 1 ≤ d) (hp : ∀ j, DegreeLE d (P j))
    (nz : ∀ j z, P j z ≠ 0) (S : Finset I) (v : I → Bool) (hT : 0 < T) :
    ∃ x : I → Bool, (∀ i ∈ S, x i = v i) ∧
      (∀ z, (∀ i ∈ S, z i = v i) → |∏ j, P j z| ≤ |∏ j, P j x|) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) ≤ Fintype.card J * expense d (Fintype.card J * d) T ∧
      ∀ z, (∀ i ∈ S, z i = v i) → signs P z ≠ signs P x →
        1 ≤ ∑ i ∈ univ.filter (fun i => z i ≠ x i), w i := by
  classical
  let F := univ.filter (fun z : I → Bool => ∀ i ∈ S, z i = v i)
  have mem : v ∈ F := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
  obtain ⟨x, hx, peak⟩ := exists_max_image F (fun z => |∏ j, P j z|) ⟨v, mem⟩
  have agree : ∀ i ∈ S, x i = v i := (mem_filter.mp hx).2
  have px := pin_eq agree
  refine ⟨x, agree, fun z hz => peak z (mem_filter.mpr ⟨mem_univ _, hz⟩), ?_⟩
  let Q (j : J) (z : I → Bool) := P j (pin S v z)
  have qm (z) : |∏ j, Q j z| ≤ |∏ j, Q j x| := by
    simp only [Q, px]
    exact peak _ (mem_filter.mpr ⟨mem_univ _, fun _ hi => if_pos hi⟩)
  obtain ⟨w, hw, cost, hit⟩ := joint_cost (P := Q) hd
    (fun j => degree_pin (hp j) S v) (fun j => nz j _) qm hT
  refine ⟨w, hw, cost, fun z hz bad => hit z ?_⟩
  intro eq
  apply bad
  funext j
  have e := congrFun eq j
  change (0 < P j (pin S v z)) = (0 < P j (pin S v x)) at e
  rw [pin_eq hz, px] at e
  exact e

end Direct.PolySign
