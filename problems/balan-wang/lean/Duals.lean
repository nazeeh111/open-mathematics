import Projections

/-! A dual basis on each row span and a two-dimensional orthogonal quotient. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}

def dual (a : ArrayR n m) (S : Sites n) (i : Fin n) : Vec m :=
  (sq (pr a (S.erase i) (a i)))⁻¹ • pr a (S.erase i) (a i)

theorem dual_null (a : ArrayR n m) (i : Fin n) {x : Vec m} (hx : Null a S x) (hi : i ∈ S) :
    ip (dual a S i) x = 0 := by
  have hn : Null a (S.erase i) x := fun j hj => hx j (mem_of_mem_erase hj)
  rw [dual,smul_ip,pr_ip _ hn,hx i hi,mul_zero]

theorem Stable.dual_ip (h : Stable a t) (hs : S.card ≤ m) (hi : i ∈ S) (hj : j ∈ S) :
    ip (a i) (dual a S j) = if j = i then 1 else 0 := by
  rw [dual,ip_smul]
  split
  next e =>
    subst j
    rw [pr_self]
    have l := card_erase_lt_of_mem hi
    exact inv_mul_cancel₀ (h.proj_pos (l.trans_le hs) (not_mem_erase _ _)).ne'
  next e =>
    rw [pr_null a _ (a j) i (mem_erase.mpr ⟨Ne.symm e,hi⟩),mul_zero]

theorem Stable.eval_sum (h : Stable a t) (hs : S.card ≤ m) (hi : i ∈ S) (c : Fin n → ℝ) :
    ip (a i) (∑ j ∈ S, c j • dual a S j) = c i := by
  rw [ip_sum,sum_eq_single_of_mem i hi]
  · rw [ip_smul,h.dual_ip hs hi hi,if_pos rfl,mul_one]
  · intro j hj hn
    rw [ip_smul,h.dual_ip hs hi hj,if_neg hn,mul_zero]

theorem Stable.recover (h : Stable a t) (hs : S.card ≤ m) (x : Vec m) :
    x - pr a S x = ∑ j ∈ S, ip (a j) x • dual a S j := by
  let y := ∑ j ∈ S, ip (a j) x • dual a S j
  have hz : Null a S (x-y) := by
    intro k hk
    rw [ip_sub]
    exact sub_eq_zero.mpr (h.eval_sum hs hk (fun j => ip (a j) x)).symm
  have e : pr a S x = x-y := by
    refine pr_unique ⟨hz, ?_⟩
    intro z hz'
    have hyv : ip y z = 0 := by
      unfold y
      rw [sum_ip]
      apply sum_eq_zero
      intro j hj
      rw [smul_ip,dual_null _ _ hz' hj,mul_zero]
    rw [sub_ip,hyv,sub_zero]
  exact by rw [e,sub_sub_cancel]

theorem Stable.coefficients (h : Stable a t) (hs : S.card = m) (x : Vec m) :
    x = ∑ i ∈ S, ip (dual a S i) x • a i := by
  apply ip_ext
  intro z
  rw [sum_ip]
  calc
    ip x z = ip x (z - pr a S z) := by rw [h.proj_full hs,sub_zero]
    _ = _ := by
      rw [h.recover hs.le,ip_sum]
      apply sum_congr rfl
      intro i _
      rw [ip_smul,smul_ip,ip_comm x,mul_comm]

theorem Stable.coeff_bound (h : Stable a t) (hs : S.card = m) (x : Vec m) :
    t * (∑ i ∈ S, ip (dual a S i) x ^ 2) ≤ sq x := by
  let c := fun i => ip (dual a S i) x
  let y := ∑ i ∈ S, c i • dual a S i
  let w := ∑ i ∈ S, c i ^ 2
  have hy : t * sq y ≤ w := by
    refine (h.bound S hs y).trans (le_of_eq ?_)
    exact sum_congr rfl (fun i hi => congrArg (· ^ 2) (h.eval_sum hs.le hi c))
  have he : ip y x = w := by
    unfold y w
    rw [sum_ip]
    exact sum_congr rfl (fun i _ => by rw [smul_ip,pow_two])
  change t*w ≤ sq x
  have hw : 0 ≤ w := sum_nonneg (fun i _ => sq_nonneg _)
  rcases hw.eq_or_lt with e | hp
  · rw [← e,mul_zero]; exact sq_ge _
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = t * ip y x ^ 2 := by rw [he]; ring
    _ ≤ t * (sq y * sq x) := mul_le_mul_of_nonneg_left (ip_sq _ _) h.pos.le
    _ ≤ _ := by rw [← mul_assoc,mul_comm (sq x)]; exact mul_le_mul_of_nonneg_right hy (sq_ge _)

theorem unit_normal (a : ArrayR n m) (hs : S.card < m) :
    ∃ x, Null a S x ∧ sq x = 1 := by
  obtain ⟨x,hx,hz,_⟩ := nullspace (fun i => row (a i)) S ∅ (by simp [hs])
  refine ⟨(Real.sqrt (sq x))⁻¹ • x, ?_, ?_⟩
  · intro i hi
    have e : ip (a i) x = 0 := hz i hi
    rw [ip_smul,e,mul_zero]
  · rw [sq_smul,inv_pow,Real.sq_sqrt (sq_ge _),inv_mul_cancel₀ (sq_pos hx).ne']

theorem Stable.line (h : Stable a t) (hs : S.card + 1 = m)
    {x : Vec m} (hx : Null a S x) (hu : sq x = 1) (z : Vec m) :
    pr a S z = ip z x • x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show S.card < (univ : Sites n).card by simp only [card_univ,Fintype.card_fin]; have := h.size; omega)
  have hc : (insert i S).card = m := by rw [card_insert_of_not_mem hi,hs]
  have he : ip (a i) x ≠ 0 := by
    intro e
    have hz : Null a (insert i S) x := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact e
      · exact hx j hj
    rw [h.trivial hc hz,sq_zero] at hu
    norm_num at hu
  let w := pr a S z
  let c := ip (a i) w / ip (a i) x
  have hn : Null a (insert i S) (w-c • x) := by
    intro j hj
    rw [ip_sub,ip_smul]
    rcases mem_insert.mp hj with rfl | hj
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ he).symm
    · rw [hx j hj,mul_zero,sub_zero]; exact pr_null _ _ _ j hj
  have eq : w = c • x := sub_eq_zero.mp (h.trivial hc hn)
  have er : ip w x = ip z x := pr_ip z hx
  have eu : ip x x = 1 := hu
  rw [eq,smul_ip,eu,mul_one] at er
  change w = _
  rw [eq,er]

structure Plane (a : ArrayR n m) (S : Sites n) (u v : Vec m) : Prop where
  left : Null a S u
  right : Null a S v
  unitL : sq u = 1
  unitR : sq v = 1
  perp : ip u v = 0
  decomp : ∀ z, pr a S z = ip z u • u + ip z v • v

theorem Plane.swap {u v : Vec m} (h : Plane a S u v) : Plane a S v u :=
  ⟨h.right,h.left,h.unitR,h.unitL,by rw [ip_comm,h.perp],
   fun z => by rw [h.decomp,add_comm]⟩

theorem Stable.plane (h : Stable a t) (hs : S.card + 2 = m) :
    ∃ u v, Plane a S u v := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show S.card < (univ : Sites n).card by simp only [card_univ,Fintype.card_fin]; have := h.size; omega)
  have hc : (insert k S).card + 1 = m := by rw [card_insert_of_not_mem hk]; omega
  obtain ⟨v,hv,hunit⟩ := unit_normal a (S := insert k S) (by omega)
  let w := pr a S (a k)
  let r := Real.sqrt (sq w)
  let u := r⁻¹ • w
  have hp : 0 < sq w := h.proj_pos (by omega) hk
  have hr : r^2 = sq w := Real.sq_sqrt hp.le
  have hx : Null a S v := fun i hi => hv i (mem_insert_of_mem hi)
  refine ⟨u,v,?_,hx,?_,hunit,?_,?_⟩
  · intro i hi
    rw [show u = r⁻¹ • w from rfl,ip_smul,show ip (a i) w = 0 from pr_null _ _ _ i hi,mul_zero]
  · unfold u
    rw [sq_smul,inv_pow,hr,inv_mul_cancel₀ hp.ne']
  · unfold u w
    rw [smul_ip,pr_ip _ hx,hv k (mem_insert_self _ _),mul_zero]
  · intro z
    rw [← h.line hc hv hunit,pr_insert]
    have he : ip z u • u = (ip z w / sq w) • w := by
      unfold u
      rw [ip_smul,smul_smul,div_eq_mul_inv,← hr,← inv_pow,pow_two]
      congr 1
      ring
    rw [he]
    rw [add_comm,sub_add_cancel]

end CriticalFrames.Geometry
end
