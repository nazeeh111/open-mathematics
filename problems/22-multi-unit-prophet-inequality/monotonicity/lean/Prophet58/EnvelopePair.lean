import Prophet58.EnvelopeWitness
import Prophet58.EnvelopeOutput

/-! Existence and the simultaneous conclusion. The longer laws covered
by the conclusion include an ordinary three-point law. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Set Threshold

/-- Only the expected maximum sum and a one-sided bound on the integrated
quantile are imposed on the output, in addition to unit mean. -/
def Eligible (k n N : ℕ) (d : Mass) (L : Law) :=
  mean L = 1 ∧ prophet L N k = prophet d.law n k ∧
  ∀ x ∈ unit, integrated L x ≤ x+d.c*weight (((n:ℝ)-k)/(N-k:ℝ)) x

variable {k m M : ℕ}

theorem encoded (k m M : ℕ) (d : Mass) (L : Law) :
    Eligible (k+1) (k+m+2) (k+M+2) d L ↔
    mean L = 1 ∧ prophet L (k+M+2) (k+1) = prophet d.law (k+m+2) (k+1) ∧
      ∀ x ∈ unit, integrated L x ≤ cap d.c (rate m M) x := by
  have r : (((k+m+2:ℕ):ℝ)-(k+1:ℕ))/(((k+M+2:ℕ):ℝ)-(k+1:ℕ)) = rate m M := by
    unfold rate
    push_cast
    congr 1 <;> ring
  unfold Eligible
  rw [r]
  rfl

theorem exists_output (k : ℕ) (h : m < M) (d : Mass)
    (hc : d.c < 1/(4*((k:ℝ)+2)))
    (p : (k:ℝ)+1+d.c*((k:ℝ)+1+1/2) < prophet d.law (k+m+2) (k+1)) :
    ∃ G : Output, Eligible (k+1) (k+m+2) (k+M+2) d G.law := by
  have hz := mul_pos (rate_pos m M) d.pos
  have ha := zero_lt_one.trans_le (middle_ge h d)
  obtain ⟨t,ht,eq⟩ := solve (cut_range h d) hz (cut_balance h d)
    (low_end h d k hc p) (high_end h d k)
  let G : Output := ⟨cut m M d.c,t,middle m M d.c,rate m M*d.c/t,
    (cut_range h d).2,ht,ha,div_pos hz ht.1⟩
  have e : G.h*G.t = rate m M*d.c := div_mul_cancel₀ _ ht.1.ne'
  refine ⟨G,(encoded k m M d G.law).mpr ⟨?_,?_,?_⟩⟩
  · rw [G.mean_eq,e]
    exact cut_balance h d
  · rw [G.benchmark]
    exact eq
  intro x hx
  rw [G.curve hx]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left x G.u) G.pos.le)
    (mul_le_mul_of_nonneg_left (min_le_right x G.t) G.rise.le)) ?_
  rw [e]
  change middle m M d.c*x+rate m M*d.c ≤ cap d.c (rate m M) x
  unfold middle cap weight
  exact le_of_eq (by ring)

theorem uniform (k : ℕ) (h : m < M) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : Mass, d.c < δ ∧ mean d.law = 1 ∧
      (∃ G : Output, Eligible (k+1) (k+m+2) (k+M+2) d G.law) ∧
      ∀ F, Eligible (k+1) (k+m+2) (k+M+2) d F →
        online d.law (k+m+2) (k+1)+d.c*(1-rate m M)/2 ≤ online F (k+M+2) (k+1) := by
  let c := fee k M (room k m M)
  have g : 0 < c := fee_pos k M (room_pos k h) (room_lt k m M)
  have v : 0 < 1/(4*((k:ℝ)+2)) := by positivity
  obtain ⟨d,hc,p⟩ := near k m (lt_min g (show (0:ℝ) < 1/4 by norm_num))
    (lt_min hd v)
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hc
  have q : (k:ℝ)+1+1/2 ≤ (k:ℝ)+m+2-min c (1/4) := by
    linarith only [min_le_right c (1/4),Nat.cast_nonneg (α:=ℝ) m]
  have t : (k:ℝ)+m+2-c ≤ (k:ℝ)+m+2-min c (1/4) :=
    sub_le_sub_left (min_le_left _ _) _
  refine ⟨d,hc₁,d.mean_one,exists_output k h d hc₂
    ((add_le_add_left (mul_le_mul_of_nonneg_left q d.pos.le) _).trans_lt p),?_⟩
  intro F b
  obtain ⟨f,e,w⟩ := (encoded k m M d F).mp b
  exact separation k h d
    ((add_le_add_left (mul_le_mul_of_nonneg_left t d.pos.le) _).trans_lt p) f e w

end
end Prophet58.CurveTransfer
