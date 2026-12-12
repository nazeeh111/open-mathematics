import GTZ.Orbit
import GTZ.AxisPerm
import GTZ.Four

/-!
The four equality classes up to signed row permutations and right
orthogonal multiplication. Disjointness and sharpness of the orbits
are independent of the covering calculation.
-/
noncomputable section
namespace GTZ
open Matrix

namespace Axes

theorem brings (s : Axes) (X : Mat) (t : Template)
    (h : Signs (s.motion.act (signed X)) t.values) :
    ∃ (w v : V), Units w ∧ Units v ∧ ∀ i j,
      (Family.ofTemplate t s.transpose).chartOf i j = w i * X (s.rp i) (s.cp j) * v j :=
  h.elim fun u hu => hu.elim fun v hv =>
    have eq := hv.2.2
    if f : s.transpose then
      ⟨v,u,hv.2.1,hv.1,fun i j => by
        have he := eq j i
        rw [s.image,if_pos f] at he
        rw [Family.oriented,if_pos f,← he]
        ring⟩
    else
      ⟨u,v,hv.1,hv.2.1,fun i j => by
        have he := eq i j
        rw [s.image,if_neg f] at he
        rw [Family.oriented,if_neg f,he]⟩

end Axes

namespace Family

def idValue : Family → ℝ
  | .a => 43/36
  | .b => 929/972
  | .bt => 961/972
  | .c => 183/196

theorem separates (t : Family) : moment t.rows = t.idValue := by
  simp only [moment,leverage,norms]
  cases t <;> norm_num [Fin.sum_univ_succ,lengths,idValue]

theorem distinct {t u : Family} (h : t.idValue = u.idValue) : t = u := by
  cases t <;> cases u <;> norm_num [idValue] at h ⊢

theorem unique {t u : Family} {U : Rows}
    (ht : Equivalent U t.rows) (hu : Equivalent U u.rows) : t = u :=
  distinct (t.separates.symm.trans (ht.moment_eq.symm.trans
    (hu.moment_eq.trans u.separates)))

theorem member {t : Family} {U : Rows} (h : Equivalent U t.rows) : ¬ Strict U :=
  fun hs => t.sharp.2 (h.strict hs)

theorem self (t : Family) : Equivalent t.rows t.rows :=
  ⟨Equiv.refl _,fun _ => 1,1,fun _ => one_pow _,by simp,Matrix.ext fun i j => by
    simp [signedRows]⟩

theorem occurs (t : Family) :
    ∃ U : Rows, Uᵀ * U = 1 ∧ Bound U ∧ ¬ Strict U ∧ Equivalent U t.rows :=
  ⟨t.rows,t.isometry,t.sharp.1,t.sharp.2,t.self⟩

end Family

/-- The source graph is in the original six row labels. Put the good
three rows first and apply the two permutations and both sets of signs. -/
theorem bring_graph (π : Split) (X A : Mat) (s : Axes) (Y : Mat)
    (r c : V) (hr : Units r) (hc : Units c)
    (h : ∀ i j, Y i j = r i * X (s.rp i) (s.cp j) * c j) :
    ∃ (e : Order6) (z : Sign6) (B : Mat), RowSigns z ∧
      signedRows (graph π X * A) e z = graph Sharp.top Y * B :=
  let δ := Equiv.sumCongr s.cp s.rp
  let e : Order6 := Sharp.top.symm.trans (δ.trans π)
  let z : Sign6 := fun k => Sum.elim c r (Sharp.top.symm k)
  let B : Mat := Matrix.of fun i j => c i * A (s.cp i) j
  let U := graph π X * A
  let W := signedRows U e z
  have hz : RowSigns z := fun k => by
    unfold z
    cases Sharp.top.symm k with
    | inl i => exact hc i
    | inr i => exact hr i
  have toprow (i j : Fin 3) : W (Sharp.top (.inl i)) j = c i * topRows U π (s.cp i) j := by
    simp only [W,signedRows,of_apply,e,Equiv.trans_apply,z,Equiv.symm_apply_apply,δ,
      Equiv.sumCongr_apply,Sum.map_inl,Sum.elim_inl,topRows,submatrix_apply,id_eq]
  have bottomrow (i j : Fin 3) :
      W (Sharp.top (.inr i)) j = r i * bottomRows U π (s.rp i) j := by
    simp only [W,signedRows,of_apply,e,Equiv.trans_apply,z,Equiv.symm_apply_apply,δ,
      Equiv.sumCongr_apply,Sum.map_inr,Sum.elim_inr,bottomRows,submatrix_apply,id_eq]
  have top : topRows W Sharp.top = B :=
    Matrix.ext fun i j => (toprow i j).trans (by
      rw [show topRows U π = A by rw [show U = graph π X * A from rfl,top_mul,top_graph,one_mul]]
      rfl)
  have bottom : bottomRows W Sharp.top = Y * B :=
    Matrix.ext fun i j => (bottomrow i j).trans (calc
      _ = r i * (X*A) (s.rp i) j := by
        rw [show bottomRows U π = X*A by
          rw [show U = graph π X * A from rfl,bottom_mul,bottom_graph]]
      _ = r i * ∑ k, X (s.rp i) (s.cp k) * A (s.cp k) j :=
        congrArg (fun a => r i * a)
          (Equiv.sum_comp s.cp (fun k => X (s.rp i) k * A k j)).symm
      _ = _ := by
        rw [Finset.mul_sum,mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h]
        change _ = r i * X (s.rp i) (s.cp k) * c k * (c k * A (s.cp k) j)
        calc
          _ = r i * X (s.rp i) (s.cp k) * A (s.cp k) j * (c k)^2 := by rw [hc k]; ring
          _ = _ := by ring)
  ⟨e,z,B,hz,same_blocks _ _ Sharp.top
    (by rw [top_mul,top_graph,one_mul]; exact top)
    (by rw [bottom_mul,bottom_graph]; exact bottom)⟩

theorem classified_equivalent {U : Rows} (hU : Uᵀ * U = 1) (h : Classified U) :
    ∃ t : Family, Equivalent U t.rows :=
  h.elim fun π hπ => hπ.elim fun X hx => hx.elim fun A ha =>
    ha.2.2.elim fun s hs => hs.elim fun v hv =>
      (s.brings X v hv).elim fun r hr => hr.elim fun c hc =>
        let t := Family.ofTemplate v s.transpose
        (bring_graph π X A s t.chartOf r c hc.1 hc.2.1 hc.2.2).elim fun e he =>
          he.elim fun z hz => hz.elim fun B hb =>
            have eq : signedRows U e z = graph Sharp.top t.chartOf * B := by
              rw [ha.1]
              exact hb.2
            (orthogonal_change _ _ _ _ _ (signed_isometry hU e hb.1) t.isometry eq
              t.represents).elim fun Q hq => ⟨t,e,z,Q,hb.1,hq⟩

/-- The signed isometry formulation, including uniqueness of the family.
The converse, disjointness, and existence of each representative are unconditional. -/
theorem four_classes (h : 0 < Grid.check 121) (U : Rows) (hU : Uᵀ * U = 1) :
    ¬ Strict U ↔ ∃! t : Family, Equivalent U t.rows :=
  ⟨fun hn => (classified_equivalent hU ((equality_charts h U hU).mp hn)).elim fun t ht =>
      ⟨t,ht,fun _ hu => Family.unique hu ht⟩,
    fun he => he.exists.elim fun _ ht => Family.member ht⟩


/-- Equality on an orbit needs no search. The signed permutation sends a
good split back to the original frame, and Q preserves the input norm. -/
theorem orbit_sharp {t : Family} {U : Rows} (h : Equivalent U t.rows) :
    Bound U ∧ ¬ Strict U :=
  ⟨h.elim fun e he => he.elim fun _ hz => hz.elim fun Q hq =>
    t.sharp.1.elim fun π hp =>
      ⟨π.trans e,fun x =>
        have norm : energy (Q *ᵥ x) = energy x := by
          have step := dotProduct_mulVec x Qᵀ (Q *ᵥ x)
          simpa only [energy,mulVec_mulVec,hq.2.1,one_mulVec,vecMul_transpose] using step.symm
        calc
          _ = energy (Q *ᵥ x) := norm.symm
          _ ≤ 6 * energy (topRows t.rows π *ᵥ (Q *ᵥ x)) := hp _
          _ = _ := by rw [mulVec_mulVec,← top_mul,← hq.2.2,signed_energy U e hq.1]⟩,
    Family.member h⟩

theorem equality_iff_unique (h : 0 < Grid.check 121) (U : Rows) (hU : Uᵀ * U = 1) :
    (Bound U ∧ ¬ Strict U) ↔ ∃! t : Family, Equivalent U t.rows :=
  ⟨fun he => (four_classes h U hU).mp he.2,
   fun he => he.exists.elim fun _ ht => orbit_sharp ht⟩

end GTZ
