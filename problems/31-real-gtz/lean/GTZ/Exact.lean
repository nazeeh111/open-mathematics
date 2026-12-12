import GTZ.Strict
import GTZ.Null

/-!
Equality in squared Plücker coordinates. Conversely, a match of the
twenty coordinates forces equality on every nonsingular triple. This
direction needs no box calculation.
-/
noncomputable section
namespace GTZ
open Matrix

/- Every unordered triple is represented, including triples of determinant
zero. Checking the three input elements separately avoids enumerating row
permutations of an entire six-row matrix. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 14000 in
theorem all_slots : ∀ a b c : Fin 6, a ≠ b → b ≠ c → c ≠ a →
    ∃ i : Index, ∀ j : Fin 3, labelPerm i (.inl j) = finSumFinEquiv.symm a ∨
      labelPerm i (.inl j) = finSumFinEquiv.symm b ∨
      labelPerm i (.inl j) = finSumFinEquiv.symm c := by decide +kernel

theorem all_labels : ∀ a b c : Pair, a ≠ b → b ≠ c → c ≠ a →
    ∃ i : Index, ∀ j : Fin 3, labelPerm i (.inl j) ∈ [a,b,c] :=
  fun a b c ha hb hc =>
    let e : Pair ≃ Fin 6 := finSumFinEquiv
    by simpa only [e,Equiv.symm_apply_apply,List.mem_cons,List.not_mem_nil,or_false] using
      all_slots (e a) (e b) (e c) (e.injective.ne ha) (e.injective.ne hb) (e.injective.ne hc)

theorem label_of_split (π σ : Split) :
    ∃ (t : Index) (e : Equiv.Perm (Fin 3)),
      ∀ i, choose π t (.inl i) = σ (.inl (e i)) :=
  let f := fun j : Fin 3 => π.symm (σ (.inl j))
  have hp : Function.Injective f :=
    fun _ _ h => Sum.inl.inj (σ.injective (π.symm.injective h))
  (all_labels (f 0) (f 1) (f 2) (hp.ne (by decide)) (hp.ne (by decide))
    (hp.ne (by decide))).elim fun t ht =>
    have hg : ∀ i : Fin 3, ∃ j, choose π t (.inl i) = σ (.inl j) :=
      fun i =>
        have h : labelPerm t (.inl i) = f 0 ∨ labelPerm t (.inl i) = f 1 ∨
            labelPerm t (.inl i) = f 2 := by
          simpa only [List.mem_cons,List.not_mem_nil,or_false] using ht i
        have link : ∀ j, labelPerm t (.inl i) = f j → choose π t (.inl i) = σ (.inl j) :=
          fun j e => (congrArg π e).trans (π.apply_symm_apply _)
        h.elim (fun e => ⟨0,link 0 e⟩) fun h' =>
          h'.elim (fun e => ⟨1,link 1 e⟩) fun e => ⟨2,link 2 e⟩
    let g := fun i => Classical.choose (hg i)
    have eq : ∀ i, choose π t (.inl i) = σ (.inl (g i)) := fun i => Classical.choose_spec (hg i)
    have hi : Function.Injective g := fun i j e =>
      Sum.inl.inj ((choose π t).injective ((eq i).trans
        ((congrArg (fun k => σ (.inl k)) e).trans (eq j).symm)))
    ⟨t, Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩), eq⟩

theorem label_preserves (U : Rows) (π σ : Split) :
    ∃ t : Index, |(topRows U (choose π t)).det| = |(topRows U σ).det| ∧
      ∀ x : V, energy (topRows U (choose π t) *ᵥ x) = energy (topRows U σ *ᵥ x) :=
  (label_of_split π σ).elim fun t ht => ht.elim fun e he =>
    have h : topRows U (choose π t) = (topRows U σ).submatrix e (Equiv.refl _) :=
      Matrix.ext fun i j => congrArg (fun k => U k j) (he i)
    ⟨t,(congrArg (fun A : Mat => |A.det|) h).trans
        (Matrix.abs_det_submatrix_equiv_equiv e (Equiv.refl _) (topRows U σ)),
      fun x => by
        rw [h]
        exact Equiv.sum_comp e (fun i => (topRows U σ *ᵥ x) i * (topRows U σ *ᵥ x) i)⟩

theorem model_value {p : Vector20} (h : Matches p) (i : Index) (hi : p i ≠ 0) :
    9/25 < p i ^ 2 ∧ scoreAt (squares p) i = 0 :=
  h.elim fun r hr => hr.elim fun e he =>
    let k := e.symm i
    have ek : e k = i := e.apply_symm_apply i
    have hq := he.2.2.2
    have eq : p i^2 = (r k:ℝ)/576 := (congrArg (fun j => p j^2) ek.symm).trans (hq k)
    have hk : r k ≠ 0 := fun hz => ne_of_gt (sq_pos_of_ne_zero hi)
      (by simpa only [hz, Int.cast_zero,zero_div] using eq)
    have h₁ := (support_info he.1).1.2.2.1 k hk
    have h₂ := (support_info he.1).2.1 k hk
    have h₃ := Int.cast_le (R := ℝ) |>.mpr h₁.1
    ⟨by norm_num at h₃; linarith only [h₃,eq], calc
      _ = ∑ j, (entry (e k) j:ℝ) * p j ^ 2 := by rw [ek]; rfl
      _ = ∑ j, (entry k j:ℝ) * ((r j:ℝ)/576) :=
        (Equiv.sum_comp e (fun j => (entry (e k) j:ℝ) * p j ^ 2)).symm.trans
          (Finset.sum_congr rfl fun j _ => by rw [he.2.2.1,hq])
      _ = ((∑ j, entry k j * r j : ℤ):ℝ) / 576 := by
        simp only [Int.cast_sum,Int.cast_mul,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
      _ = 0 := by rw [h₂,Int.cast_zero,zero_div]⟩

theorem witness_zero_score (A B : Mat) (ha : A.det ≠ 0) (hs : score A B = 0) :
    ∃ x : V, x ≠ 0 ∧ energy (B *ᵥ x) = 5 * energy (A *ᵥ x) :=
  let C := chart A B
  have he : C*A = B := chart_mul A B ha
  have h := neighboring A B C he
  have hk : (kMat C).det = 0 :=
    have z : A.det^2 * (kMat C).det = 0 := by
      unfold score at hs
      rw [show (kMat C).det = _ from (shift (Cᵀ*C)).2.2]
      linarith only [hs,h.1,h.2.1,h.2.2]
    (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ ha)
  (singular_witness (kMat C * A) (by rw [det_mul,hk,zero_mul])).elim fun x hx =>
    have eq := form_k C (A *ᵥ x)
    ⟨x,hx.1,by
      rw [mulVec_mulVec,mulVec_mulVec,he,hx.2,dotProduct_zero] at eq
      exact (sub_eq_zero.mp eq.symm).symm⟩

def RealizesModel (U : Rows) : Prop :=
  ∃ (π : Split) (X A : Mat), U = graph π X * A ∧ 0 < A.det^2 ∧
    Within (graph π X) ∧ Matches (signed X)

def Tight (U : Rows) (σ : Split) : Prop :=
  (∀ x : V, energy x ≤ 6 * energy (topRows U σ *ᵥ x)) ∧
  ∃ x : V, x ≠ 0 ∧ energy x = 6 * energy (topRows U σ *ᵥ x)

theorem tight_of_score (U : Rows) (hU : Uᵀ * U = 1) (σ : Split)
    (ha : (topRows U σ).det ≠ 0) (hs : score (topRows U σ) (bottomRows U σ) = 0)
    (hb : adjacent (bottomRows U σ) (topRows U σ) < 25 * (topRows U σ).det^2) :
    Tight U σ :=
  ⟨fun x => by
    linarith only [split_energy U hU σ x, good_block _ _ (sq_pos_of_ne_zero ha) hs.ge (Or.inr hb) x],
   (witness_zero_score _ _ ha hs).elim fun x hx =>
      ⟨x,hx.1,by linarith only [hx.2, split_energy U hU σ x]⟩⟩

theorem score_of_label (π : Split) (X : Mat) (t : Index) :
    score (topRows (graph π X) (choose π t)) (bottomRows (graph π X) (choose π t)) =
      scoreAt (squares (signed X)) t :=
  have h := chosen_complement π (graph π X) t
  by
    rw [← volume_eq π, score_formula, ← choose_near, ← choose_near]
    simp only [volumes, h.1, h.2, score]

theorem score_scale (A B C : Mat) :
    score (A*C) (B*C) = C.det^2 * score A B := by
  simp only [score, adjacent_mul, det_mul, mul_pow]
  ring

theorem chosen_tight (π : Split) (X A : Mat)
    (hu : (graph π X * A)ᵀ * (graph π X * A) = 1) (hw : Within (graph π X))
    (hm : Matches (signed X)) (hA : 0 < A.det^2) (t : Index)
    (ha : (topRows (graph π X * A) (choose π t)).det ≠ 0) :
    Tight (graph π X * A) (choose π t) :=
  let W := graph π X
  let σ := choose π t
  have hdet : (topRows (W*A) σ).det = signed X t * A.det := by
    rw [top_mul,det_mul,block_det]
  have ht : signed X t ≠ 0 := fun h => ha (hdet.trans (by rw [h,zero_mul]))
  have hz := model_value hm t ht
  have hs : score (topRows (W*A) σ) (bottomRows (W*A) σ) = 0 := by
    rw [top_mul,bottom_mul,score_scale,score_of_label,hz.2,mul_zero]
  have hb : adjacent (bottomRows W σ) (topRows W σ) ≤ 9 :=
    have h := chosen_complement π W t
    by simpa only [h.1,h.2] using adjacent_le_nine W hw (choose π (opp t))
  have b : adjacent (bottomRows W σ) (topRows W σ) < 25 * (signed X t)^2 :=
    by linarith only [hb,hz.1]
  tight_of_score _ hu σ ha hs (by
    rw [hdet,mul_pow,bottom_mul,top_mul,adjacent_mul]
    linarith only [mul_lt_mul_of_pos_left b hA])

theorem all_tight (U : Rows) (hU : Uᵀ * U = 1) (hm : RealizesModel U)
    (σ : Split) (ha : (topRows U σ).det ≠ 0) : Tight U σ :=
  hm.elim fun π hπ => hπ.elim fun X hx => hx.elim fun A hA =>
    (label_preserves U π σ).elim fun t ht =>
      have hn : (topRows U (choose π t)).det ≠ 0 :=
        fun e => ha (abs_eq_zero.mp (ht.1.symm.trans (by rw [e,abs_zero])))
      have hc : Tight U (choose π t) :=
        hA.1.symm ▸ chosen_tight π X A (hA.1 ▸ hU) hA.2.2.1 hA.2.2.2 hA.2.1 t (hA.1 ▸ hn)
      ⟨fun x => (hc.1 x).trans (congrArg (fun z : ℝ => 6*z) (ht.2 x)).le,
        hc.2.elim fun x hv => ⟨x,hv.1,hv.2.trans (congrArg (fun z : ℝ => 6*z) (ht.2 x))⟩⟩

theorem model_not_strict (U : Rows) (hU : Uᵀ * U = 1) (hm : RealizesModel U) : ¬ Strict U :=
  fun he => he.elim fun σ hs =>
    if h : (topRows U σ).det = 0 then
      (singular_witness _ h).elim fun x hx =>
        have hv := hs x hx.1
        have hb : 0 < energy x := energy_pos hx.1
        by rw [hx.2,show energy 0 = 0 by simp [energy],mul_zero] at hv; exact (not_lt.mpr hb.le) hv
    else
      (all_tight _ hU hm σ h).2.elim fun x hx => (ne_of_lt (hs x hx.1)) hx.2

theorem iff_model (hc : BoxCover) (U : Rows) (hU : Uᵀ * U = 1) :
    ¬ Strict U ↔ RealizesModel U :=
  ⟨maximal_model hc U hU,model_not_strict U hU⟩

end GTZ
