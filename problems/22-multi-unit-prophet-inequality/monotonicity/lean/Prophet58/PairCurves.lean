import Prophet58.PairPotential

/-! Interpolating the two potentials converts the grid inequalities
to simultaneous inequalities for every real time increment. -/
namespace Prophet58.Pair
noncomputable section

def clear (t : ℝ) (k : ℕ) (g : ℝ) := ∀ i : ℕ, (i:ℝ) ≤ t → allowed i k g

def inc (F G : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ {s t g u : ℝ}, 0 ≤ s → s ≤ t → 0 ≤ g → 0 ≤ u → clear t k g →
    (t-s)*(u*(g^2-G t)-penalty u) ≤ 1024*(F t-F s)

theorem interpolate {P Q : ℕ → ℝ} {k : ℕ} (hq : Monotone Q)
    (hs : ∀ (i : ℕ) (g u : ℝ), 0 ≤ g → 0 ≤ u → permit i k g →
       u*(g^2-Q i)-penalty u ≤ 1024*(P (i+1)-P i)) :
    inc (interp P) (interp Q) k := by
  intro s t g u hv hst hg hu h
  apply positive_slope hv hst
  intro i hi
  have a := hs i g u hg hu (fun j hj => h j ((Nat.cast_le.mpr hj).trans hi))
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (entry_le hq hi) _) hu) le_rfl) a

structure Curves where
  last : ℝ → ℝ
  first : ℝ → ℝ
  zero : last 0 = 0 ∧ first 0 = 0
  bounds : ∀ t, 0 ≤ t → 0 ≤ last t ∧ last t ≤ first t ∧ first t ≤ 727/2000
  last_mono : ∀ s t, 0 ≤ s → s ≤ t → last s ≤ last t
  last_move : inc last last 6
  first_move : inc first (fun t => first t-last t) 4

theorem curves : Nonempty Curves := by
  obtain ⟨F,G,hf,hg,h⟩ := validated pieces_checked
  simp only [toReal,Nat.cast_zero,zero_div] at hf hg
  have d (i : ℕ) := (h i (Nat.zero_le _)).2
  have a : Monotone F := monotone_nat_of_le_succ fun i => (d i).1
  have b : Monotone (fun i => G i-F i) := by
    apply monotone_nat_of_le_succ
    intro i
    dsimp
    linarith only [(d i).2.1]
  have c : Monotone G := by
    apply monotone_nat_of_le_succ
    intro i
    linarith only [(d i).1,(d i).2.1]
  refine ⟨⟨interp F,interp G,by simp only [interp_zero,hf,hg,true_and],
    ?_,fun _ _ hp ht => interp_mono a hp ht,?_,?_⟩⟩
  · intro t ht
    have e := interp_mono a le_rfl ht
    have r := interp_mono b le_rfl ht
    rw [interp_zero,hf] at e
    rw [interp_zero,hg,hf,sub_zero,diff] at r
    exact ⟨e,sub_nonneg.mp r,(bracket ht (c (Nat.le_succ _))).2.trans (h _ (by omega)).1⟩
  · exact interpolate a (fun i => (d i).2.2.1)
  · have eq : interp (fun i => G i-F i) = fun t => interp G t-interp F t := funext (diff G F)
    rw [← eq]
    intro s t g u hs ht hg hu h
    exact interpolate (P := G) (k := 4) b (fun i => (d i).2.2.2) hs ht hg hu h

def instant (N : ℝ) (b : ℕ) := 1024*b/N

theorem move {F G : ℝ → ℝ} {k b : ℕ} {N p g : ℝ}
    (h : inc F G k) (hn : 0 < N) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hc : clear (instant N (b+1)) k g) :
    p*(g^2-G (instant N (b+1))) ≤ F (instant N (b+1))-F (instant N b)+fee N p := by
  have e : instant N (b+1)-instant N b=1024/N := by
    rw [instant,instant,Nat.cast_succ]
    ring
  have l := h (s := instant N b) (u := N*p)
    (by unfold instant; positivity) (sub_nonneg.mp (by rw [e];positivity))
    hg (by positivity) hc
  rw [e,div_mul_eq_mul_div,div_le_iff₀ hn] at l
  rw [fee,← sub_le_iff_le_add,sub_le_comm,le_div_iff₀ hn]
  linarith only [l]

end
end Prophet58.Pair
