import Prophet58.AffineMargin
import Prophet58.AffineShort
import Prophet58.AffineFew

/-! Coverage includes every selection budget, with a separate
unbounded interval for each rejection budget. -/
namespace Prophet58.Affine.Grid
noncomputable section

def ready (M l u q c : ℕ) : Bool :=
  decide (4 ≤ l) && margin l M c && price u M q c

def Span (M l u : ℕ) : Prop := ∀ K, l ≤ K → (u=0 ∨ K ≤ u) →
    ∃ a b q c : ℕ, a ≤ K ∧ (b=0 ∨ K ≤ b) ∧
      ready M a b q c=true ∧ Chart (M-1) q c

theorem span (M l u : ℕ) {q c : ℕ} (grid : Chart (M-1) q c)
    (ok : ready M l u q c = true) : Span M l u :=
  fun _ hl hu => ⟨l,u,q,c,hl,hu,ok,grid⟩

theorem join {M i j k : ℕ} (l : Span M i j) (r : Span M (j+1) k) :
    Span M i k := by
  intro n lo hi
  rcases le_or_gt n j with h|h
  · exact l n lo (Or.inr h)
  · exact r n h hi

theorem apply_span (jet : Moment.Jet.cover 8 0 0 2 = true)
    {k m : ℕ} (hm : 4 ≤ m+2) (hk : 4 ≤ k+1) (v : Span (m+2) 4 0) :
    Drop (k+1) (m+2) := by
  obtain ⟨a,b,q,c,lo,hi,r,chart⟩ := v (k+1) hk (Or.inl rfl)
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨C⟩ := calibration k m
  have low := Moment.estimate_bound jet hk hm C
  have l := r.1.1
  have h := margin_all (by omega : 0 < a) lo hm r.1.2
  unfold allowed at h
  push_cast at h
  have g := div_pos (size_pos (by positivity : 0 < (k+1:ℝ))
    (by positivity : 0 < (m+2:ℝ))) (show (0:ℝ)<400 by norm_num)
  have e : c/(S:ℝ) < deficit C.t := by linarith only [g,h,low]
  have d := cost_bound C hi r.2 e chart
  apply transfer C
  unfold saving
  linarith only [low,d,h]

theorem assemble (jet : Moment.Jet.cover 8 0 0 2 = true)
    (two_data : Band.covers 2 63) (three_data : Trio.covers 0 48)
    (v₂ : Chart 1 1000000 141000000000) (v₃ : Chart 2 1000000 197660000000)
    (v : ∀ M, 4 ≤ M → M ≤ 12 → Span M 4 0)
    {K M : ℕ} (hk : 1 ≤ K) (hm : 1 ≤ M) (hu : M ≤ 12) : Drop K M := by
  by_cases h : K=1
  · subst K;exact one_selection M hm
  by_cases g : M=1
  · subst M;exact first K hk
  obtain ⟨k,rfl⟩ : ∃ k, K=k+1 := ⟨K-1,by omega⟩
  by_cases l : M=2
  · subst M;exact second v₂ k
  by_cases z : M=3
  · subst M;exact third v₃ (by omega)
  obtain ⟨m,rfl⟩ : ∃ m, M=m+2 := ⟨M-2,by omega⟩
  by_cases r : k=1
  · subst k;exact two two_data (by omega) (by omega)
  by_cases s : k=2
  · subst k;exact three three_data (by omega)
  exact apply_span jet (by omega) (by omega) (v _ (by omega) hu)

end
end Prophet58.Affine.Grid
