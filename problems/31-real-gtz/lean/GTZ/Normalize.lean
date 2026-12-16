import GTZ.Minors

/-! Maximum-volume coordinates on the set of three-dimensional real subspaces. -/
noncomputable section
namespace GTZ
open Matrix

theorem complete_split (f : Fin 3 → Fin 6) (hf : Function.Injective f) :
    ∃ π : Split, ∀ i, π (.inl i) = f i :=
  let a : Fin 3 ↪ Fin 6 := ⟨f, hf⟩
  let e := a.toEquivRange
  have hc : Fintype.card (Fin 3) = Fintype.card (↥(Set.range a)ᶜ) := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr e]
    norm_num
  let g := Fintype.equivOfCardEq hc
  ⟨(Equiv.sumCongr e g).trans (Equiv.sumCompl (· ∈ Set.range a)), fun _ => rfl⟩


theorem det_row_sum (A : Mat) (j : Fin 3) (g : Fin 6 → V) :
    (A.updateRow j (∑ i, g i)).det = ∑ i, (A.updateRow j (g i)).det :=
  (Matrix.detRowAlternating : V [⋀^Fin 3]→ₗ[ℝ] ℝ).map_update_sum Finset.univ j g A

theorem row_span (U : Rows) (hU : Uᵀ * U = 1) (j : Fin 3) :
    (∑ i, U i j • U i) = (1 : Mat) j :=
  funext fun k => by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply, transpose_apply]
      using congrArg (fun A : Mat => A j k) hU

theorem replace_nonsingular (U : Rows) (hU : Uᵀ * U = 1) (A : Mat) (j : Fin 3)
    (hj : A j = (1 : Mat) j) (h : A.det ≠ 0) :
    ∃ k, (A.updateRow j (U k)).det ≠ 0 :=
  have eq : (∑ i, (A.updateRow j (U i j • U i)).det) = A.det :=
    calc
      _ = (A.updateRow j (∑ i, U i j • U i)).det :=
        (det_row_sum A j (fun i => U i j • U i)).symm
      _ = _ := by rw [row_span U hU j, ← hj, updateRow_eq_self]
  (Finset.exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne eq h)).elim fun k hk =>
    ⟨k, fun he => hk.2 (by rw [det_updateRow_smul, he, mul_zero])⟩

theorem has_basis (U : Rows) (hU : Uᵀ * U = 1) :
    ∃ π : Split, (topRows U π).det ≠ 0 :=
  have h := replace_nonsingular U hU 1 0 rfl (by simp)
  h.elim fun a ha =>
    let A := (1 : Mat).updateRow 0 (U a)
    have hA : A 1 = (1 : Mat) 1 := updateRow_ne (by decide)
    (replace_nonsingular U hU A 1 hA ha).elim fun b hb =>
      let B := A.updateRow 1 (U b)
      have hB : B 2 = (1 : Mat) 2 :=
        (updateRow_ne (by decide : (2 : Fin 3) ≠ 1)).trans (updateRow_ne (by decide))
      (replace_nonsingular U hU B 2 hB hb).elim fun c hc =>
        let C := B.updateRow 2 (U c)
        let f : Fin 3 → Fin 6 := ![a,b,c]
        have hf : ∀ i, C i = U (f i) := by
          intro i
          fin_cases i <;> rfl
        have hi : Function.Injective f :=
          fun i j e => Classical.byContradiction (fun hne => hc (det_zero_of_row_eq (M := C) hne
            ((hf i).trans ((congrArg U e).trans (hf j).symm))))
        (complete_split f hi).elim fun π hπ =>
          have hC : topRows U π = C := Matrix.ext fun i j =>
            congrFun ((congrArg U (hπ i)).trans (hf i).symm) j
          ⟨π, ne_of_eq_of_ne (congrArg det hC) hc⟩

theorem maximum_split (U : Rows) (hU : Uᵀ * U = 1) :
    ∃ π : Split, 0 < (topRows U π).det^2 ∧
      ∀ σ : Split, (topRows U σ).det^2 ≤ (topRows U π).det^2 :=
  (has_basis U hU).elim fun τ ht =>
    (Finset.exists_max_image Finset.univ (fun σ => (topRows U σ).det^2)
      ⟨τ, Finset.mem_univ _⟩).elim fun π hπ =>
        ⟨π, lt_of_lt_of_le (sq_pos_of_ne_zero ht) (hπ.2 τ (Finset.mem_univ _)),
          fun σ => hπ.2 σ (Finset.mem_univ _)⟩

def graph (π : Split) (X : Mat) : Rows :=
  Matrix.of fun i => Sum.elim (1 : Mat) X (π.symm i)

theorem top_graph (π : Split) (X : Mat) : topRows (graph π X) π = 1 :=
  Matrix.ext fun i j => by simp [topRows, graph]

theorem bottom_graph (π : Split) (X : Mat) : bottomRows (graph π X) π = X :=
  Matrix.ext fun i j => by simp [bottomRows, graph]

theorem top_mul (U : Rows) (π : Split) (A : Mat) :
    topRows (U*A) π = topRows U π * A := rfl

theorem bottom_mul (U : Rows) (π : Split) (A : Mat) :
    bottomRows (U*A) π = bottomRows U π * A := rfl

theorem same_blocks (A B : Rows) (π : Split)
    (h : topRows A π = topRows B π) (k : bottomRows A π = bottomRows B π) : A = B :=
  Matrix.ext fun i j =>
    have step : ∀ v, A (π v) j = B (π v) j :=
      fun v => match v with
      | .inl a => congrArg (fun M : Mat => M a j) h
      | .inr a => congrArg (fun M : Mat => M a j) k
    by simpa only [Equiv.apply_symm_apply] using step (π.symm i)

theorem normalize (U : Rows) (π : Split) (h : (topRows U π).det ≠ 0) :
    U = graph π (chart (topRows U π) (bottomRows U π)) * topRows U π :=
  same_blocks _ _ π (by rw [top_mul, top_graph, one_mul])
    (by rw [bottom_mul, bottom_graph, chart_mul _ _ h])

theorem scale_admissible {a b c d t : ℝ} (ht : 0 < t)
    (h : Admissible (t*a) (t*b) (t*c) (t*d)) : Admissible a b c d :=
  h.elim (fun h₁ => Or.inl (le_of_mul_le_mul_left (by linarith only [h₁]) ht))
    fun h₂ => Or.inr ⟨le_of_mul_le_mul_left (by linarith only [h₂.1]) ht,
      le_of_mul_le_mul_left (by linarith only [h₂.2]) ht⟩

/-- Arbitrary ordered row splits in graph coordinates. -/
def Within (W : Rows) := ∀ σ : Split, (topRows W σ).det^2 ≤ 1
def Passes (W : Rows) := ∀ σ : Split,
  Admissible ((topRows W σ).det^2) (adjacent (topRows W σ) (bottomRows W σ))
    (adjacent (bottomRows W σ) (topRows W σ)) ((bottomRows W σ).det^2)

theorem within_normalized (W : Rows) (A : Mat) (h : 0 < A.det^2)
    (hm : ∀ σ : Split, (topRows (W*A) σ).det^2 ≤ A.det^2) : Within W :=
  fun σ => le_of_mul_le_mul_right (by
    simpa only [top_mul, det_mul, mul_pow, one_mul] using hm σ) h

theorem passes_normalized (W : Rows) (A : Mat) (h : 0 < A.det^2)
    (ha : Passes (W*A)) : Passes W :=
  fun σ => scale_admissible h (by
    simpa only [top_mul, bottom_mul, det_mul, mul_pow, adjacent_mul,
      mul_comm _ (A.det^2)] using ha σ)

theorem failed_normal (U : Rows) (hU : Uᵀ * U = 1) (h : ¬ Bound U) :
    ∃ (π : Split) (X A : Mat), U = graph π X * A ∧ 0 < A.det^2 ∧
      Within (graph π X) ∧ Passes (graph π X) :=
  (maximum_split U hU).elim fun π hp =>
    let A := topRows U π
    let X := chart A (bottomRows U π)
    have hA : A.det ≠ 0 := fun e => (by simpa [A, e] using hp.1)
    have hn : U = graph π X * A := normalize U π hA
    have ha : Passes U := survives U hU h
    ⟨π, X, A, hn, hp.1, within_normalized _ A hp.1
      (fun σ => (congrArg (fun R : Rows => (topRows R σ).det^2) hn.symm).le.trans
        (hp.2 σ)), passes_normalized _ A hp.1 (hn ▸ ha)⟩

def exchange (π : Split) (i j : Fin 3) : Split :=
  (Equiv.swap (.inl j) (.inr i)).trans π

theorem exchange_top (W : Rows) (π : Split) (i j : Fin 3) :
    topRows W (exchange π i j) =
      (topRows W π).updateRow j (bottomRows W π i) :=
  Matrix.ext fun k l =>
    if h : k = j then by
      simp [topRows, bottomRows, exchange, updateRow_apply, Equiv.swap_apply_def, h]
    else by simp [topRows, bottomRows, exchange, updateRow_apply, Equiv.swap_apply_def, h]

theorem adjacent_le_nine (W : Rows) (hw : Within W) (π : Split) :
    adjacent (topRows W π) (bottomRows W π) ≤ 9 :=
  have h : ∀ i j : Fin 3, ((topRows W π).updateRow j (bottomRows W π i)).det^2 ≤ 1 :=
    fun i j => by simpa only [exchange_top] using hw (exchange π i j)
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by norm_num

theorem entry_le_one (π : Split) (X : Mat) (hw : Within (graph π X)) (i j : Fin 3) :
    (X i j)^2 ≤ 1 :=
  have hs : ((1 : Mat).updateRow j (X i)).det = X i j := by
    simpa only [← vecMul_eq_sum, vecMul_one, det_one, smul_eq_mul, mul_one] using
      det_updateRow_sum (1 : Mat) j (X i)
  by simpa only [exchange_top, top_graph, bottom_graph, hs] using hw (exchange π i j)

theorem score_mul (X A : Mat) : score A (X*A) = A.det^2 * score 1 X :=
  have ha : adjacent A (X*A) = A.det^2 * adjacent 1 X := by
    simpa only [one_mul] using adjacent_mul 1 X A
  have hb : adjacent (X*A) A = A.det^2 * adjacent X 1 := by
    simpa only [one_mul] using adjacent_mul X 1 A
  by
    simp only [score, ha, hb, det_mul, det_one]
    ring

theorem pull_back (π : Split) (X A : Mat) (hw : Within (graph π X))
    (hA : 0 < A.det^2) (hd : 0 ≤ score 1 X)
    (hU : (graph π X * A)ᵀ * (graph π X * A) = 1) :
    Bound (graph π X * A) :=
  have ha : adjacent 1 X ≤ 9 := by
    simpa only [top_graph, bottom_graph] using adjacent_le_nine _ hw π
  have hb : adjacent A (X*A) < 10 * A.det^2 :=
    calc
      _ = A.det^2 * adjacent 1 X := by simpa only [one_mul] using adjacent_mul 1 X A
      _ < A.det^2 * 10 := mul_lt_mul_of_pos_left (by linarith only [ha]) hA
      _ = _ := mul_comm _ _
  have hs : 0 ≤ score A (X*A) := (mul_nonneg hA.le hd).trans (score_mul X A).symm.le
  bound_of_score _ hU π
    (by simpa only [top_mul, top_graph, one_mul] using hA)
    (by simpa only [top_mul, bottom_mul, top_graph, bottom_graph, one_mul] using hs)
    (Or.inl (by simpa only [top_mul, bottom_mul, top_graph, bottom_graph, one_mul] using hb))

/-- The remaining obligation is expressed solely in the bounded graph coordinates. -/
def ChartTest : Prop :=
  ∀ (π : Split) (X : Mat), Within (graph π X) → Passes (graph π X) → 0 ≤ score 1 X

theorem of_chart_test (h : ChartTest) (U : Rows) (hU : Uᵀ * U = 1) : Bound U :=
  Classical.byContradiction fun hbad =>
    (failed_normal U hU hbad).elim fun π h₁ => h₁.elim fun X h₂ => h₂.elim fun A h₃ =>
      have hw := h₃.2.2.1
      have hd := h π X hw h₃.2.2.2
      have hu' : (graph π X * A)ᵀ * (graph π X * A) = 1 := h₃.1 ▸ hU
      hbad (h₃.1.symm ▸ pull_back π X A hw h₃.2.1 hd hu')

end GTZ
