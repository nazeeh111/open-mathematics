import Prophet58.RegretDual

/-! Positive extension with one channel for all exhausted visits. A scalar
slack permits the excess bound as an inequality. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold


variable {k m : ℕ} {s c : ℝ} {f : ℝ → ℝ} {D : Table}

theorem scale_pool (k m : ℕ) (s c : ℝ) (f : ℝ → ℝ) :
    pool k m s (c • f) = c*pool k m s f := by
  simp only [pool,supply_mul,Pi.smul_apply,smul_eq_mul]
  ring

theorem cap_dual (hs : s ∈ unit) (hf : Continuous f) (h : Under k (m+1) D f)
    (hc : 0 ≤ c) (hb : ∀ q ∈ unit, f q ≤ c*q) :
    pool k m s f ≤ D k (m+1)+c*value (k+1) (k+m+2) s := by
  have p (u : ℝ) (hu : 0 < u) (v : c ≤ u) :
      pool k m s f ≤ D k (m+1)+u*value (k+1) (k+m+2) s := by
    have a : Continuous (u⁻¹ • f) := continuous_const.mul hf
    have b (q : ℝ) (hq : q ∈ unit) : (u⁻¹ • f) q ≤ q := by
      rw [Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hu]
      exact (hb q hq).trans (mul_le_mul_of_nonneg_right v hq.1)
    have e := dual hs a (h.smul (inv_nonneg.mpr hu.le)) b
    rw [scale_pool,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hu,
      mul_add,mul_inv_cancel_left₀ hu.ne'] at e
    exact e
  rcases hc.eq_or_lt with h0|hp
  · subst c
    have y := tendsto_one_div_add_atTop_nhds_zero_nat
    have z := (y.mul_const (value (k+1) (k+m+2) s)).const_add (D k (m+1))
    exact ge_of_tendsto' z fun n => p _ (by positivity) (by positivity)
  · exact p _ hp le_rfl

abbrev Domain := (Table × Threshold.Test) × ℝ
abbrev Outputs (k m : ℕ) :=
  (Index k (m+1) → Threshold.Test) × Threshold.Test × ℝ

def identity : Threshold.Test := ⟨fun x => x,continuous_id⟩

def assign (k m : ℕ) : Domain →ₗ[ℝ] Outputs k m where
  toFun x := (requirement k (m+1) x.1,x.1.2+x.2 • identity,x.2)
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) (Prod.ext ?_ rfl)
    change x.1.2+y.1.2+(x.2+y.2) • identity =
      x.1.2+x.2 • identity + (y.1.2+y.2 • identity)
    rw [add_smul]
    ac_rfl
  map_smul' t x := by
    refine Prod.ext (map_smul _ _ _) (Prod.ext ?_ rfl)
    change t • x.1.2 + (t*x.2) • identity = t • (x.1.2+x.2 • identity)
    rw [smul_add,mul_smul]

def price (k m : ℕ) (s : ℝ) : Domain →ₗ[ℝ] ℝ where
  toFun x := x.1.1 k (m+1)+pool k m s x.1.2+x.2*value (k+1) (k+m+2) s
  map_add' x y := by
    have e : supply k m ⇑(x.1.2+y.1.2) = supply k m x.1.2 + supply k m y.1.2 :=
      map_add (budget k m) _ _
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,pool,e,ContinuousMap.add_apply]
    ring
  map_smul' t x := by
    change t*x.1.1 k (m+1)+pool k m s (t • ⇑x.1.2)+t*x.2*value (k+1) (k+m+2) s =
      t*(x.1.1 k (m+1)+pool k m s x.1.2+x.2*value (k+1) (k+m+2) s)
    rw [scale_pool]
    ring

def cone (k m : ℕ) : ConvexCone ℝ (Outputs k m) where
  carrier := {z | z.1 ∈ polars k (m+1) ∧ (∀ x ∈ unit, 0 ≤ z.2.1 x) ∧ 0 ≤ z.2.2}
  smul_mem' _ hc _ h := ⟨fun i q hq => mul_nonneg hc.le (h.1 i q hq),
    fun q hq => mul_nonneg hc.le (h.2.1 q hq),mul_nonneg hc.le h.2.2⟩
  add_mem' _ hx _ hy := ⟨fun i q hq => add_nonneg (hx.1 i q hq) (hy.1 i q hq),
    fun q hq => add_nonneg (hx.2.1 q hq) (hy.2.1 q hq),add_nonneg hx.2.2 hy.2.2⟩

theorem payable_cap (hs : s ∈ unit) (x : Domain) (hx : assign k m x ∈ cone k m) :
    0 ≤ price k m s x := by
  let f := (-1:ℝ) • (x.1.2 : ℝ → ℝ)
  have cf : Continuous f := continuous_const.mul x.1.2.continuous
  have u : Under k (m+1) x.1.1 f := by
    intro j hj b hb q hq
    let i : Index k (m+1) := (⟨j,by omega⟩,⟨b,by omega⟩)
    have z : 0 ≤ cell x.1.1 j b q + x.1.2 q := hx.1 i q hq
    change -1*x.1.2 q ≤ _
    linarith only [z]
  have l : ∀ q ∈ unit, f q ≤ x.2*q := by
    intro q hq
    have z : 0 ≤ x.1.2 q + x.2*q := hx.2.1 q hq
    change -1*x.1.2 q ≤ _
    linarith only [z]
  have e := cap_dual hs cf u (show 0 ≤ x.2 from hx.2.2) l
  unfold f at e
  rw [scale_pool] at e
  change 0 ≤ x.1.1 k (m+1)+pool k m s x.1.2+x.2*value (k+1) (k+m+2) s
  linarith only [e]

end
end Prophet58.Regret

/-! The live components satisfy the usual flow equation. The remaining
component records all visits after the last legal acceptance. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold


variable {k m : ℕ} {s : ℝ}

theorem cofinal (z : Outputs k m) : ∃ x, assign k m x+z ∈ cone k m := by
  have h : ∀ i, ∃ b : ℝ, ∀ q ∈ unit, b ≤ z.1 i q := by
    intro i
    obtain ⟨q,_,hq⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (z.1 i).continuous.continuousOn
    exact ⟨z.1 i q, fun x hx => hq hx⟩
  choose b hb using h
  let a := Finset.univ.inf' Finset.univ_nonempty b
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    z.2.1.continuous.continuousOn
  let l := min a (z.2.1 u)
  refine ⟨((0,ContinuousMap.const ℝ (-l)),|z.2.2|),?_,?_,?_⟩
  · intro i q hq
    change 0 ≤ cell 0 i.1 i.2 q + (-l) + z.1 i q
    rw [zero_cell,zero_add,neg_add_eq_sub,sub_nonneg]
    exact (min_le_left a _).trans ((Finset.inf'_le b (Finset.mem_univ i)).trans (hb i q hq))
  · intro q hq
    change 0 ≤ -l + |z.2.2| * q + z.2.1 q
    linarith only [(show l ≤ z.2.1 q from (min_le_right _ _).trans (hu hq)),
      mul_nonneg (abs_nonneg z.2.2) hq.1]
  · change 0 ≤ |z.2.2| + z.2.2
    linarith only [neg_le_abs z.2.2]

structure Allocation (k m : ℕ) (s : ℝ) where
  live : Index k (m+1) → Probe
  past : Probe
  pos : ∀ i, Positive (live i)
  pos_past : Positive past
  total : ∀ f : Threshold.Test, (∑ i, live i f)+past f = pool k m s f
  root : ∀ D : Table, ∑ i, live i (cells D i.1 i.2) = D k (m+1)
  fee : past identity ≤ value (k+1) (k+m+2) s

theorem balance (k m : ℕ) (hs : s ∈ unit) : Nonempty (Allocation k m s) := by
  obtain ⟨G,hG,hp⟩ := extend_image (assign k m) (price k m s) (cone k m)
    ⟨fun _ _ _ => le_rfl,fun _ _ => le_rfl,le_rfl⟩ (payable_cap hs) cofinal
  let live : Index k (m+1) → Probe := fun i =>
    { toFun := fun f => G (component i f,0,0)
      map_add' := fun x y => by
        simpa using map_add G (component i x,0,0) (component i y,0,0)
      map_smul' := fun c x => by
        simpa using map_smul G c (component i x,0,0) }
  let past : Probe :=
    { toFun := fun f => G (0,f,0)
      map_add' := fun x y => by simpa using map_add G (0,x,0) (0,y,0)
      map_smul' := fun c x => by simpa using map_smul G c (0,x,0) }
  have read (y : Index k (m+1) → Threshold.Test) :
      ∑ i, live i (y i) = G (y,0,0) := by
    change (∑ i, G (component i (y i),0,0)) = _
    rw [← map_sum]
    congr 1
    apply Prod.ext
    · simp only [Prod.fst_sum,total_identity]
    · apply Prod.ext <;> simp [Prod.snd_sum,Prod.fst_sum]
  refine ⟨⟨live,past,?_,?_,?_,?_,?_⟩⟩
  · intro i f hf
    apply hp (component i f,0,0)
    refine ⟨?_,fun _ _ => le_rfl,le_rfl⟩
    intro j q hq
    change 0 ≤ (if i=j then f else (0:Threshold.Test)) q
    split
    · exact hf _ hq
    · exact le_rfl
  · intro f hf
    exact hp (0,f,0) ⟨fun _ _ _ => le_rfl,hf,le_rfl⟩
  · intro f
    rw [read (fun _ => f)]
    change G (_,0,0)+G (0,f,0) = _
    rw [← map_add]
    have e : assign k m ((0,f),0) = ((fun _ => f),0,0)+(0,f,0) := by
      ext <;> simp [assign,requirement,cells,zero_cell]
    rw [← e,hG]
    simp [price]
  · intro D
    rw [read (fun i => cells D i.1 i.2)]
    have e : assign k m ((D,0),0) = ((fun i => cells D i.1 i.2),0,0) := by
      ext <;> simp [assign,requirement]
    rw [← e,hG]
    simp [price,pool,supply]
  · have e : assign k m ((0,0),1) = (0,identity,0)+(0,0,1) := by
      ext <;> simp [assign,requirement,cells,zero_cell]
    have a := hG ((0,0),1)
    rw [e,map_add] at a
    have b := hp (0,0,1) ⟨fun _ _ _ => le_rfl,fun _ _ => le_rfl,zero_le_one⟩
    change G (0,identity,0) ≤ _
    simp [price,pool,supply] at a
    exact (le_add_of_nonneg_right b).trans_eq a

end
end Prophet58.Regret
