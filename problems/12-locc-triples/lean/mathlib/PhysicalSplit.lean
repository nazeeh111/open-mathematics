import GammaProtocol

/-!
The geometric output equations imply the exact physical tree, with both
complementary outcomes, all message slots and all readout labels.
-/

namespace LOCC.Six
open Matrix LOCC.QuquartTree
noncomputable section

theorem two_frame {P : Gate} (herm : Pᴴ=P) (square : P*P=P) (tr : trace P=2) :
    ∃ M : Frame, Mᴴ*M=1 ∧ M*Mᴴ=P := by
  have nonzero : P ≠ 0 := by
    intro h
    rw [h,trace_zero] at tr
    norm_num at tr
  obtain ⟨u,uu,pu⟩ := projector_vector square nonzero
  have adj : uᴴ * P = uᴴ := by
    simpa only [conjTranspose_mul,herm] using congrArg Matrix.conjTranspose pu
  have h : (P-u*uᴴ)ᴴ=P-u*uᴴ := by
    rw [conjTranspose_sub,herm,conjTranspose_mul,conjTranspose_conjTranspose]
  have hu : (P-u*uᴴ)*u=0 := by
    rw [Matrix.sub_mul,pu,Matrix.mul_assoc,uu,Matrix.mul_one,sub_self]
  have sq : (P-u*uᴴ)*(P-u*uᴴ)=P-u*uᴴ := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc (P-u*uᴴ) u,hu,Matrix.zero_mul,sub_zero,
      Matrix.sub_mul,square,Matrix.mul_assoc,adj]
  have t : trace (P-u*uᴴ)=1 := by
    rw [trace_sub,tr,trace_mul_comm,uu,trace_one]
    norm_num
  obtain ⟨v,vv,total⟩ := rank_one_projector h sq t
  have zero : vᴴ * u = 0 := calc
    _ = vᴴ * ((v*vᴴ)*u) := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,vv,Matrix.one_mul]
    _ = 0 := by rw [total,hu,Matrix.mul_zero]
  have rev : uᴴ * v = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg Matrix.conjTranspose zero
  let M : Frame := Matrix.of fun i j => if j = 0 then u i () else v i ()
  refine ⟨M,?_,?_⟩
  · apply Matrix.ext
    intro i j
    rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl
    · change (uᴴ*u) () () = _
      rw [uu]; simp
    · change (uᴴ*v) () () = _
      rw [rev]; simp
    · change (vᴴ*u) () () = _
      rw [zero]; simp
    · change (vᴴ*v) () () = _
      rw [vv]; simp
  · calc
      _ = u*uᴴ + v*vᴴ := by
        apply Matrix.ext
        intro i j
        simp [Matrix.mul_apply,Fin.sum_univ_two,M]
      _ = P := by rw [total,add_comm,sub_add_cancel]

structure GoodSplit (U : Input) (w : V) (n : Label → V) : Prop where
  supports : Supports w n
  images : ∀ i, U i * supportP w (n 0) * (U i)ᴴ = supportP w (n i)
  traces : ∀ i j, i ≠ j → trace (supportP w (n 0) * ((U i)ᴴ * U j)) = 0

theorem GoodSplit.complement {U : Input} {w : V} {n : Label → V}
    (h : GoodSplit U w n) (hu : orthogonalUnitaries U) :
    GoodSplit U w (fun i => -n i) := by
  have eq (i : Label) : supportP w (-n i) = 1-supportP w (n i) := by
    rw [← support_complement w (n i),add_comm,add_sub_cancel_right]
  refine ⟨h.supports.negate,?_,?_⟩
  · intro i
    rw [eq,eq,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      Matrix.mul_eq_one_comm.mp (hu.1 i),h.images]
  · intro i j ne
    rw [eq,Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_orthogonal hu ne,
      h.traces i j ne,sub_zero]

theorem branch_frame {U : Input} {w : V} {n : Label → V}
    (h : GoodSplit U w n) (hu : orthogonalUnitaries U) :
    ∃ M : Frame, Mᴴ*M=1 ∧ M*Mᴴ=supportP w (n 0) ∧
      continuation (fun i => U i * M) := by
  obtain ⟨herm,proj,tr⟩ := support_orthoprojector h.supports.unit (h.supports.units 0)
    (h.supports.orth 0)
  obtain ⟨M,norm,range⟩ := two_frame herm proj tr
  refine ⟨M,norm,range,?_⟩
  apply support_continuation h.supports
  · intro i
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (U i)ᴴ (U i),
      hu.1,Matrix.mul_one,norm]
  · intro i
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ M Mᴴ,range,h.images]
  · intro i j ne
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Mᴴ (U i)ᴴ (U j),
      trace_mul_comm,← Matrix.mul_assoc,range,h.traces i j ne]

theorem physical_split {U : Input} {w : V} {n : Label → V}
    (h : GoodSplit U w n) (hu : orthogonalUnitaries U) : exactTree U := by
  obtain ⟨M,unit,pm,cm⟩ := branch_frame h hu
  obtain ⟨N,_,pn,cn⟩ := branch_frame (h.complement hu) hu
  let e : Qubit := Matrix.of (fun i _ => if i = 0 then 1 else 0)
  have ee : eᴴ*e=1 := by
    apply Matrix.ext
    intro i j
    cases i
    cases j
    simp [e,Matrix.mul_apply,Fin.sum_univ_two]
  have norm : (M*e)ᴴ * (M*e) = 1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Mᴴ M,
      unit,Matrix.mul_one,ee]
  have image : M*Mᴴ*(M*e) = M*e := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc M Mᴴ M,unit,Matrix.mul_one]
  apply binary_tree (M := ![M,N]) _ _ unit norm image
  · rw [Fin.sum_univ_two]
    change M*Mᴴ+N*Nᴴ=1
    rw [pm,pn,support_complement]
  · intro i
    rcases binary_cases i with rfl | rfl
    · exact cm
    · exact cn

end
#print axioms physical_split
end LOCC.Six
