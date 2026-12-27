import Restrictions
import Restoration
import Exchanges

/-! Squared row-volume identities for frames with orthogonal column spaces.
The hypotheses allow independent global scalings on either side.
The common probability law in the paper follows from proportionality. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m p : ℕ} {a : ArrayR n m} {b : ArrayR n p}
    {t u : ℝ} {S T : Sites n} {i j k : Fin n}

def CrossOrthogonal (a : ArrayR n m) (b : ArrayR n p) : Prop :=
  ∀ x y, (∑ l, ip (a l) x * ip (b l) y) = 0

/-- On replacing a row in a basis the factor in squared volume
is the square of the corresponding coefficient. -/
theorem Stable.projected_exchange (h : Stable a t) (hs : S.card = m)
    (hi : i ∈ S) (j : Fin n) :
    sq (pr a (S.erase i) (a j)) =
      rowDistSq a S i * (ip (a j) (dual a S i))^2 := by
  have hproj := pr_insert a (S.erase i) i (a j)
  rw [insert_erase hi, h.proj_full hs] at hproj
  have he := sub_eq_zero.mp hproj.symm
  unfold rowDistSq dual
  rw [ip_smul,he,sq_smul,div_eq_mul_inv]
  ring

theorem Stable.volume_exchange (h : Stable a t) (hs : S.card = m)
    (hi : i ∈ S) (hj : j ∉ S) :
    wt a (insert j (S.erase i)) = wt a S * (ip (a j) (dual a S i))^2 := by
  have lt := (card_erase_lt_of_mem hi).trans_eq hs
  have out : j ∉ S.erase i := fun e => hj (mem_of_mem_erase e)
  rw [h.volume_insert lt out,h.projected_exchange hs hi,
      h.volume_erase hs.le hi,rowDistSq,mul_assoc]

/-- Complementary charts are negative transposes. -/
theorem CrossOrthogonal.exchange (c : CrossOrthogonal a b)
    (h : Stable a t) (g : Stable b u) (hs : S.card = m) (hc : Sᶜ.card = p)
    (hi : i ∈ S) (hj : j ∈ Sᶜ) :
    ip (a j) (dual a S i) = - ip (b i) (dual b Sᶜ j) := by
  let f (l : Fin n) := ip (a l) (dual a S i) * ip (b l) (dual b Sᶜ j)
  have e : (∑ l, f l) = 0 := c _ _
  have x : (∑ l ∈ S, f l) = ip (b i) (dual b Sᶜ j) := by
    rw [sum_eq_single_of_mem i hi]
    · unfold f
      rw [h.dual_ip hs.le hi hi,if_pos rfl,one_mul]
    · intro l hl hn
      unfold f
      rw [h.dual_ip hs.le hl hi,if_neg hn.symm,zero_mul]
  have y : (∑ l ∈ Sᶜ, f l) = ip (a j) (dual a S i) := by
    rw [sum_eq_single_of_mem j hj]
    · unfold f
      rw [g.dual_ip hc.le hj hj,if_pos rfl,mul_one]
    · intro l hl hn
      unfold f
      rw [g.dual_ip hc.le hl hj,if_neg hn.symm,mul_zero]
  rw [← sum_add_sum_compl S f,x,y] at e
  linarith only [e]

/-- Squared gamma in the paper. -/
def testSq (a : ArrayR n m) (S : Sites n) (i j : Fin n) : ℝ :=
  sq (pr a (S.erase i) (a j))

theorem CrossOrthogonal.cancel (c : CrossOrthogonal a b)
    (h : Stable a t) (g : Stable b u) (hs : S.card = m) (hc : Sᶜ.card = p)
    (hi : i ∈ S) (hk : k ∈ S) (hj : j ∈ Sᶜ) :
    rowDistSq a S i * testSq a S k j * testSq b Sᶜ j i =
      rowDistSq a S k * testSq a S i j * testSq b Sᶜ j k := by
  unfold testSq
  rw [h.projected_exchange hs hk,h.projected_exchange hs hi,
      g.projected_exchange hc hj,g.projected_exchange hc hj,
      c.exchange h g hs hc hi hj,c.exchange h g hs hc hk hj]
  ring

/-- All ratios of squared basis volumes agree under complementation. -/
theorem CrossOrthogonal.volumes (c : CrossOrthogonal a b)
    (h : Stable a t) (g : Stable b u) (dim : m+p=n)
    (hs : S.card = m) (ht : T.card = m) :
    wt a S * wt b Tᶜ = wt a T * wt b Sᶜ := by
  have goal (R : Sites n) : ∀ V : Sites n, V \ T = R → V.card = m →
       wt a V * wt b Tᶜ = wt a T * wt b Vᶜ := by
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      intro V hv hc
      by_cases same : V = T
      · rw [same]
      have hi' : ¬ V ⊆ T := fun e => same (eq_of_subset_of_card_le e (by omega))
      have hj' : ¬ T ⊆ V := fun e => same (eq_of_subset_of_card_le e (by omega)).symm
      obtain ⟨i, hi, hit⟩ := not_subset.mp hi'
      obtain ⟨j, hjt, hj⟩ := not_subset.mp hj'
      have cj : j ∈ Vᶜ := mem_compl.mpr hj
      have ci : i ∉ Vᶜ := fun hx => mem_compl.mp hx hi
      have ne : i ≠ j := by intro e; exact hit (e.symm ▸ hjt)
      let W := insert j (V.erase i)
      have out : j ∉ V.erase i := fun e => hj (mem_of_mem_erase e)
      have hw : W.card = m := by
        unfold W
        rw [card_insert_of_not_mem out,card_erase_add_one hi,hc]
      have small : W \ T ⊂ R := by
        rw [←hv]
        constructor
        · intro x hx
          obtain ⟨hxw,hxt⟩ := mem_sdiff.mp hx
          rcases mem_insert.mp hxw with rfl | hxv
          · exact False.elim (hxt hjt)
          exact mem_sdiff.mpr ⟨mem_of_mem_erase hxv,hxt⟩
        · intro sub
          have y := (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨hi,hit⟩))).1
          exact (mem_insert.mp y).elim ne (not_mem_erase i V)
      have hwc : Wᶜ = insert i (Vᶜ.erase j) := by
        ext x
        simp only [W,mem_compl,mem_insert,mem_erase]
        by_cases xi : x = i
        · subst x
          simp [ne]
        by_cases xj : x = j
        · subst x
          simp [ne.symm]
        simp [xi,xj]
      have he := ih _ small W rfl hw
      have cc : Vᶜ.card = p := by rw [card_compl,Fintype.card_fin,hc]; omega
      have pos := h.exchange_coord hc hi out
      unfold W at hwc
      change wt a (insert j (V.erase i)) * wt b Tᶜ = wt a T * wt b (insert j (V.erase i))ᶜ at he
      rw [hwc,h.volume_exchange hc hi hj,g.volume_exchange cc cj ci,
          ← neg_eq_iff_eq_neg.mpr (c.exchange h g hc cc hi cj),neg_sq] at he
      apply mul_right_cancel₀ (pow_ne_zero 2 pos)
      calc
        _ = wt a V * (ip (a j) (dual a V i))^2 * wt b Tᶜ := by ring
        _ = _ := by rw [he]; ring
  exact goal _ S rfl hs

/-- Averages over uniformly ordered bases can be written as subset
sums, since every subset has the same number of orders. -/
def volumeMean (a : ArrayR n m) (f : Sites n → ℝ) : ℝ :=
  (∑ V ∈ level n m, f V * (Real.sqrt (wt a V))⁻¹) /
    (∑ V ∈ level n m, (Real.sqrt (wt a V))⁻¹)

private theorem complement_sum (dim : m+p=n) (f : Sites n → ℝ) :
    (∑ V ∈ level n p, f V) = ∑ V ∈ level n m, f Vᶜ := by
  refine sum_bij' (fun V _ => Vᶜ) (fun W _ => Wᶜ) ?_ ?_ ?_ ?_ ?_
  · intro V hv
    apply in_level.mpr
    rw [card_compl,Fintype.card_fin,in_level.mp hv]
    omega
  · intro W hw
    apply in_level.mpr
    rw [card_compl,Fintype.card_fin,in_level.mp hw]
    omega
  · intro V _
    exact compl_compl _
  · intro W _
    exact compl_compl _
  · intro V _
    simp

theorem Stable.reciprocal_pos (h : Stable a t) :
    0 < ∑ V ∈ level n m, (Real.sqrt (wt a V))⁻¹ := by
  have hn : (level n m).Nonempty := powersetCard_nonempty.mpr
    (show m ≤ (univ : Sites n).card by simpa using h.size)
  exact sum_pos (fun _ hs => inv_pos.mpr (Real.sqrt_pos.mpr
            (h.weight_pos (in_level.mp hs).le))) hn

/-- Equality of the normalized reciprocal-volume laws for every test. -/
theorem CrossOrthogonal.mean (c : CrossOrthogonal a b)
    (h : Stable a t) (g : Stable b u) (dim : m+p=n) (f : Sites n → ℝ) :
    volumeMean a f = volumeMean b (fun V => f Vᶜ) := by
  unfold volumeMean
  apply (div_eq_div_iff h.reciprocal_pos.ne' g.reciprocal_pos.ne').mpr
  rw [complement_sum dim (fun V => (Real.sqrt (wt b V))⁻¹),
      complement_sum dim (fun V => f Vᶜ * (Real.sqrt (wt b V))⁻¹)]
  simp only [compl_compl,sum_mul]
  apply sum_congr rfl
  intro V hv
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro W hw
  have hs := in_level.mp hv
  have ht := in_level.mp hw
  have e := congrArg (fun x : ℝ => (Real.sqrt x)⁻¹) (c.volumes h g dim hs ht)
  dsimp only at e
  rw [Real.sqrt_mul (h.weight_pos hs.le).le,
      Real.sqrt_mul (h.weight_pos ht.le).le,mul_inv_rev,mul_inv_rev] at e
  rw [mul_assoc,mul_comm (Real.sqrt (wt a V))⁻¹, e,mul_assoc]

structure Complementary (a : ArrayR n m) (b : ArrayR n p) : Prop where
  dimension : m+p=n
  rows : ∀ i j, ip (a i) (a j) + ip (b i) (b j) = if i=j then 1 else 0
  left : IsParseval a
  right : IsParseval b

theorem Complementary.symm (d : Complementary a b) : Complementary b a :=
  ⟨(Nat.add_comm _ _).trans d.dimension,
   fun i j => (add_comm _ _).trans (d.rows i j), d.right, d.left⟩

def synth (a : ArrayR n m) (S : Sites n) (v : Vec n) : Vec m :=
  ∑ i ∈ S, v i • a i

theorem Complementary.split_sq (d : Complementary a b) (S : Sites n) (v : Vec n) :
    sq (synth a S v) + sq (synth b S v) = ∑ i ∈ S, v i ^ 2 := by
  unfold sq synth
  rw [sum_ip,sum_ip S (fun i => v i • b i),← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [smul_ip,smul_ip,← mul_add,ip_sum,ip_sum,← sum_add_distrib]
  simp_rw [ip_smul,←mul_add,d.rows]
  rw [sum_eq_single_of_mem i hi]
  · simp [pow_two]
  · intro j _ ne
    simp [ne.symm]

theorem Stable.synth_lower (h : Stable a t) {S : Sites n}
    (hs : S.card = m) (v : Vec n) :
    t * (∑ i ∈ S, v i ^ 2) ≤ sq (synth a S v) := by
  have f (i) (hi : i ∈ S) : ip (dual a S i) (synth a S v) = v i := by
    rw [ip_comm,synth,sum_ip,sum_eq_single_of_mem i hi]
    · rw [smul_ip,h.dual_ip hs.le hi hi,if_pos rfl,mul_one]
    · intro j hj hn
      rw [smul_ip,h.dual_ip hs.le hj hi,if_neg hn.symm,mul_zero]
  have r := h.coeff_bound hs (synth a S v)
  rw [sum_congr rfl (fun i hi => congrArg (· ^ 2) (f i hi))] at r
  exact r

theorem Stable.le_one (h : Stable a t) (ha : IsParseval a)
    {S : Sites n} (hs : S.card = m) (hm : 0 < m) : t ≤ 1 := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
  let z := dual a S i
  have p : 0 < sq z := sq_pos (h.dual_nonzero hs hi)
  apply le_of_mul_le_mul_right _ p
  rw [one_mul]
  refine (h.bound _ hs z).trans ?_
  rw [←ha]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem Stable.complement (h : Stable a t) (d : Complementary a b)
    (hm : 0 < m) : Stable b t := by
  have dim := d.dimension
  refine ⟨by omega, h.pos, ?_⟩
  intro T ht x
  let S := Tᶜ
  have hs : S.card = m := by
    rw [show S = Tᶜ from rfl, card_compl,Fintype.card_fin,ht]
    omega
  let v : Vec n := fun i => ip (b i) x
  let E := ∑ i ∈ S, v i ^ 2
  have en : 0 ≤ E := sum_nonneg (fun _ _ => sq_nonneg _)
  have th := h.le_one d.left hs hm
  have ev : ip (synth b S v) x = E := by
    rw [synth,sum_ip]
    exact sum_congr rfl (fun _ _ => by rw [smul_ip,pow_two])
  have hi : sq (synth b S v) ≤ (1-t)*E := by
    change sq (synth b S v) ≤ (1-t)*(∑ i ∈ S, v i ^ 2)
    linarith only [d.split_sq S v,h.synth_lower hs v]
  have he : E ≤ (1-t)*sq x := by
    rcases en.eq_or_lt with hz|hp
    · rw [←hz]
      exact mul_nonneg (sub_nonneg.mpr th) (sq_ge _)
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = ip (synth b S v) x ^ 2 := by rw [ev,pow_two]
      _ ≤ sq (synth b S v) * sq x := ip_sq _ _
      _ ≤ (1-t) * E * sq x := mul_le_mul_of_nonneg_right hi (sq_ge _)
      _ = _ := by ring
  have eq : (∑ i ∈ T, ip (b i) x ^ 2) + E = sq x :=
    (sum_add_sum_compl T (fun i => ip (b i) x ^ 2)).trans (d.right x)
  linarith only [he,eq]

theorem Complementary.stable_iff (d : Complementary a b)
    (hm : 0 < m) (hp : 0 < p) : Stable a t ↔ Stable b t :=
  ⟨fun h => h.complement d hm,fun h => h.complement d.symm hp⟩

/-- The output spaces of complementary Parseval systems are orthogonal. -/
theorem Complementary.cross (d : Complementary a b) : CrossOrthogonal a b := by
  intro x y
  let v : Vec n := fun i => ip (a i) x
  have eq : sq (synth a univ v) + sq (synth b univ v) = sq x :=
    (d.split_sq univ v).trans (d.left x)
  have ev : ip (synth a univ v) x = sq x := by
    rw [synth,sum_ip,← d.left x]
    exact sum_congr rfl (fun _ _ => by rw [smul_ip,pow_two])
  have ge := sq_ge (synth a univ v - x)
  rw [sq,sub_ip,ip_sub,ip_sub,ip_comm x (synth a univ v),ev] at ge
  have z : synth b univ v = 0 := by
    apply sq_eq_zero
    unfold sq at eq ev ge ⊢
    have nz := sq_ge (synth b univ v)
    unfold sq at nz
    linarith only [eq,ge,nz]
  calc
    _ = ip (synth b univ v) y := by
      rw [synth,sum_ip]
      exact sum_congr rfl (fun _ _ => by rw [smul_ip])
    _ = 0 := by rw [z,zero_ip]

theorem Complementary.dual_mean (d : Complementary a b) (hm : 0 < m)
    (h : Stable a t) (f : Sites n → ℝ) :
    volumeMean a f = volumeMean b (fun V => f Vᶜ) :=
  d.cross.mean h (h.complement d hm) d.dimension f

/-- Four controlled absolute normal evaluations imply a ratio bound on
the two squared distances. L and U refer to squared evaluations. -/
theorem Complementary.distance_comparison (d : Complementary a b)
    (hm : 0 < m) (h : Stable a t) (hs : S.card = m)
    (hi : i ∈ S) (hk : k ∈ S) (hj : j ∈ Sᶜ) {L U : ℝ} (lo : 0 ≤ L)
    (x : L ≤ testSq a S i j) (y : L ≤ testSq b Sᶜ j k)
    (z : testSq a S k j ≤ U) (w : testSq b Sᶜ j i ≤ U) :
    rowDistSq a S k * L^2 ≤ rowDistSq a S i * U^2 := by
  have dim := d.dimension
  have hc : Sᶜ.card = p := by rw [card_compl,Fintype.card_fin,hs]; omega
  have k0 : 0 ≤ rowDistSq a S k := sq_ge _
  have i0 : 0 ≤ rowDistSq a S i := sq_ge _
  have z0 : 0 ≤ testSq a S k j := sq_ge _
  have w0 : 0 ≤ testSq b Sᶜ j i := sq_ge _
  calc
    _ ≤ rowDistSq a S k * testSq a S i j * testSq b Sᶜ j k := by
      rw [pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul x y lo (lo.trans x)) k0
    _ = _ := (d.cross.cancel h (h.complement d hm) hs hc hi hk hj).symm
    _ ≤ _ := by
      rw [pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul z w w0 (z0.trans z)) i0

#print axioms CriticalFrames.Geometry.Complementary.distance_comparison
#print axioms CriticalFrames.Geometry.Complementary.dual_mean
#print axioms CriticalFrames.Geometry.Complementary.stable_iff
#print axioms CriticalFrames.Geometry.CrossOrthogonal.mean
#print axioms CriticalFrames.Geometry.CrossOrthogonal.exchange
#print axioms CriticalFrames.Geometry.CrossOrthogonal.cancel
#print axioms CriticalFrames.Geometry.CrossOrthogonal.volumes
end CriticalFrames.Geometry
end
