import Prophet58.PolarCalibrated

/-! Exact finite cutoff recursion, comparisons of the original infima
and the cost at an actual calibrated cutoff. -/
namespace Prophet58.Polar
noncomputable section
open Real

theorem direct_cost (m j b : ℕ) {cap y : ℝ}
    (hc : 0 ≤ cap) (pc : cap ≤ 1) (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    sSup {z | Gate.Pay m cap j b y z} =
      sSup {z | ∃ x C, Line m cap j b x C ∧ z = x*y-C} :=
  comparison m j b hc pc hy hu

theorem direct_price (m j b : ℕ) {cap y : ℝ}
    (hc : 0 ≤ cap) (pc : cap ≤ 1) (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2)
    (G : Charge cap) :
    sSup {z | G.Net m j b y z} =
      sSup {z | ∃ x C, G.Bid m j b x C ∧ z = x*y-C} :=
  G.dual m j b hc pc hy hu

theorem direct_attainment (m j b : ℕ) {cap y : ℝ}
    (hc : 0 ≤ cap) (pc : cap ≤ 1) (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2)
    (G : Charge cap) (hg : ContinuousOn G.price (Set.Icc 0 cap)) :
    (∃ x C, G.Bid m j b x C ∧ G.optimum m j b y = x*y-C ∧ G.Net m j b y (x*y-C)) ∧
    (∃ x C, Line m cap j b x C ∧ sSup {z | Gate.Pay m cap j b y z} = x*y-C ∧
      Gate.Pay m cap j b y (x*y-C)) :=
  ⟨G.attained m j b hc pc hg hy hu,attained m j b hc pc hy hu⟩

theorem direct_original (k m : ℕ) :
    let r := IID.ratioInf (k+1) (k+m+3)
    ∃ C : Calibration k m, ∀ (G : Charge C.p) (z : ℝ),
      (∀ x A, G.Bid m (k+1) (m+2) x A →
        x*(m+2:ℝ)-A + sumFee G.price C.t + z ≤ (k+1:ℝ)*(1-r)) →
      r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.ratioInf (k+1) (k+m+2) :=
  root_test k m

theorem direct_examples :
    Real.sqrt (7/(108*π)) < (14367:ℝ)/100000 ∧
    14367/100000 * Real.sqrt ((1/20:ℝ)*32) < sSup {z | Gate.Pay 30 (1/20) 6 32 32 z} ∧
    143724/1000000 * Real.sqrt ((1/20:ℝ)*34) < sSup {z | Gate.Pay 32 (1/20) 6 34 34 z} := by
  refine ⟨gaussian,?_,?_⟩
  · simpa only [Gate.attainable,Nat.cast_ofNat,show (30:ℝ)+2=32 by norm_num] using counter32
  · simpa only [Gate.attainable,Nat.cast_ofNat,show (32:ℝ)+2=34 by norm_num] using counter34

private theorem cutoff_tail (m : ℕ) (p : ℝ) :
    Calibration.betaTail 1 m p = (1-p)^(m+1)*(1+(m+1:ℝ)*p) := by
  have q : ((m:ℝ)+3)*Calibration.betaTail 1 m p =
      Pair.area m p 1 (fun _ => 1) := by
    rw [Calibration.betaTail,Pair.normalization,Pair.area,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Pair.density,Beta.dens,pow_one]
    ring
  rw [Pair.area_mass,Pair.mass,Pair.mass,sub_self,zero_pow (by omega : m+1 ≠ 0),
    zero_mul,zero_mul,sub_zero] at q
  apply mul_left_cancel₀ (show (m:ℝ)+3 ≠ 0 by positivity)
  rw [q]
  ring

theorem direct_separator :
    let v := fun n => sInf (Set.range fun L : Law =>
        sSup (IID.rewards L n 2) / (∫ w, sSup (IID.topKSums w 2) ∂IID.draws L n))
    (Nonempty (Calibration 1 156) ∧ 419/500 < v 160 ∧
      (∀ C : Calibration 1 156, 1/20 < C.p ∧
        2*(1-v 160) + 27/1000 < sSup (Gate.attainable 2 156 C.p)) ∧
      1/(200*(160:ℝ)^2) ≤ v 159 - v 160) ∧
    (∃ p ∈ Set.Ioo (0:ℝ) 1, 2*(1-v 160) = 158*v 160*((1-p)^159*(1+159*p))) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, 2*(1-v 160) = 158*v 160*((1-p)^159*(1+159*p)) →
      1/20 < p ∧ 2*(1-v 160) + 27/1000 < sSup (Gate.attainable 2 156 p) ∧
      ∀ z : ℝ, 0 ≤ z → ∃ x A, Line 156 p 2 158 x A ∧ 2*(1-v 160) < 158*x-A+z) := by
  let r := IID.ratioInf 2 160
  have ct (p : ℝ) : Calibration.betaTail 1 158 p = (1-p)^159*(1+159*p) := by
    simpa only [Nat.cast_ofNat,show (158:ℝ)+1=159 by norm_num] using cutoff_tail 158 p
  have hr : 419/500 < r := actual160.2.1
  refine ⟨actual160,?_,?_⟩
  · obtain ⟨C⟩ := actual160.1
    refine ⟨C.p,C.support,?_⟩
    change 2*(1-r) = 158*r*((1-C.p)^159*(1+159*C.p))
    unfold r
    rw [← ct,IID.original (by decide : 2 ≤ 160)]
    have e := C.tail_identity
    norm_num only [Nat.cast_one,Nat.cast_ofNat,
      show (1:ℝ)+1=2 by norm_num,show (156:ℝ)+2=158 by norm_num] at e
    exact e
  intro p hp e
  change 2*(1-r)=158*r*((1-p)^159*(1+159*p)) at e
  rw [← ct] at e
  have h : 1/20 < p := by
    apply lt_of_not_ge
    intro hle
    have t := Affine.tail_anti (k:=1) (m:=158) hp.1 hle (by norm_num)
    have a : 0 ≤ Calibration.betaTail 1 158 p := Affine.tail_nonneg hp
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 5/6 ≤ r by linarith only [hr]) (by norm_num : (0:ℝ) ≤ 158)) a
    linarith only [e,tail158,b,t,hr]
  have lift : 2*(1-r)+27/1000 < sSup (Gate.attainable 2 156 p) := by
    linarith only [price160 h.le hp.2,hr]
  refine ⟨h,lift,?_⟩
  intro z hz
  obtain ⟨x,A,f,hx,_⟩ := attained 156 2 158 hp.1 hp.2
    (by norm_num : (0:ℝ) ≤ 158) (by norm_num)
  have u : sSup (Gate.attainable 2 156 p) = x*158-A := by
    simpa only [Gate.attainable,Nat.cast_ofNat,show (156:ℝ)+2=158 by norm_num] using hx
  refine ⟨x,A,f,?_⟩
  change 2*(1-r)<158*x-A+z
  linarith only [lift,u,hz]

end
end Prophet58.Polar

#check Prophet58.Polar.direct_cost
#check Prophet58.Polar.direct_price
#check Prophet58.Polar.direct_attainment
#check Prophet58.Polar.direct_original
#check Prophet58.Polar.direct_examples
#check Prophet58.Polar.direct_separator
#check Prophet58.Polar.seeded
#check Prophet58.Polar.Charge.convex
#check Prophet58.Polar.tree_bound
#check Prophet58.Polar.failure

#print axioms Prophet58.Polar.direct_cost
#print axioms Prophet58.Polar.direct_price
#print axioms Prophet58.Polar.direct_attainment
#print axioms Prophet58.Polar.direct_original
#print axioms Prophet58.Polar.direct_examples
#print axioms Prophet58.Polar.direct_separator
#print axioms Prophet58.Polar.power
#print axioms Prophet58.Polar.contact
#print axioms Prophet58.Polar.tangent
#print axioms Prophet58.Polar.combine
#print axioms Prophet58.Polar.slope
#print axioms Prophet58.Polar.tight
#print axioms Prophet58.Polar.opposite
#print axioms Prophet58.Polar.pass
#print axioms Prophet58.Polar.nonneg
#print axioms Prophet58.Polar.more
#print axioms Prophet58.Polar.incoming_mass
#print axioms Prophet58.Polar.shift
#print axioms Prophet58.Polar.Below.zero
#print axioms Prophet58.Polar.Below.last
#print axioms Prophet58.Polar.Below.inherit_left
#print axioms Prophet58.Polar.Below.inherit_right
#print axioms Prophet58.Polar.Grid.denominator
#print axioms Prophet58.Polar.Grid.scale_pos
#print axioms Prophet58.Polar.Grid.tests
#print axioms Prophet58.Polar.Grid.strict32
#print axioms Prophet58.Polar.Grid.strict34
#print axioms Prophet58.Polar.Grid.certificate32
#print axioms Prophet58.Polar.Grid.certificate34
#print axioms Prophet58.Polar.Below.step
#print axioms Prophet58.Polar.Line.minorant
#print axioms Prophet58.Polar.represented
#print axioms Prophet58.Polar.comparison
#print axioms Prophet58.Polar.initial
#print axioms Prophet58.Polar.Grid.sound
#print axioms Prophet58.Polar.Grid.dominating
#print axioms Prophet58.Polar.counter32
#print axioms Prophet58.Polar.counter34
#print axioms Prophet58.Polar.tree
#print axioms Prophet58.Polar.tree_bound
#print axioms Prophet58.Polar.Charge.Net.upper
#print axioms Prophet58.Polar.Charge.Net.expand
#print axioms Prophet58.Polar.Charge.Net.shifted
#print axioms Prophet58.Polar.Charge.Net.le_optimum
#print axioms Prophet58.Polar.Charge.tree_net
#print axioms Prophet58.Polar.Charge.tree_le
#print axioms Prophet58.Polar.Charge.Minor.step
#print axioms Prophet58.Polar.Charge.Bid.minorant
#print axioms Prophet58.Polar.Charge.Net.represented
#print axioms Prophet58.Polar.Charge.Bid.bound
#print axioms Prophet58.Polar.Charge.optimum_le
#print axioms Prophet58.Polar.Charge.dual
#print axioms Prophet58.Polar.Charge.interval
#print axioms Prophet58.Polar.Charge.convex
#print axioms Prophet58.Polar.gain_le
#print axioms Prophet58.Polar.original
#print axioms Prophet58.Polar.seeded
#print axioms Prophet58.Polar.gaussian
#print axioms Prophet58.Polar.failure
#print axioms Prophet58.Polar.root_test
#print axioms Prophet58.Polar.Charge.Param.closed
#print axioms Prophet58.Polar.Charge.Param.compact
#print axioms Prophet58.Polar.Charge.pairs_succ
#print axioms Prophet58.Polar.Charge.compact
#print axioms Prophet58.Polar.Charge.attained
#print axioms Prophet58.Polar.free_iff
#print axioms Prophet58.Polar.attained
#print axioms Prophet58.Polar.Grid.certificate158
#print axioms Prophet58.Polar.lower160
#print axioms Prophet58.Polar.tail158
#print axioms Prophet58.Polar.separator160
#print axioms Prophet58.Polar.raise_cutoff
#print axioms Prophet58.Polar.skip_to
#print axioms Prophet58.Polar.price160
#print axioms Prophet58.Polar.separate160
#print axioms Prophet58.Polar.actual160
