import WangYang

/-!
# One temporary copy

This proof adapts the top-degree construction of @yhay81 (WangYang,
`AJT.kv`) to the list bound with one unit of deficiency. The change
in the stopping condition is essential. The choice of the last axis and
the replacement of one label are handled separately.

Upstream notation: `ak` is deficiency, `F 3 E` triples all positions,
`z E H` counts those outside H, `Y` is the complex at given weight and
exterior degree, `M` its differential, `cQ` the central polynomial space.
-/

noncomputable section
namespace AJT.Graded
open MvPolynomial
open scoped Classical

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Vec (r : ℕ) := Fin r → ZMod 5
private abbrev axis (n : ℕ) : Vec (n+1) := Pi.single (Fin.last n) 1
private abbrev reduced {n : ℕ} (E : List (Vec (n+1))) : List (Vec n) :=
  (E.map (S n)).filter (fun v => decide (v ≠ 0))
private abbrev high (r : ℕ) := Finsupp.equivFunOnFinite.symm (fun _ : Fin r => 4)
private def Detected {r : ℕ} (L : List (Vec r)) : Prop :=
  ∃ G ∈ Y L (r*5) r, coeff (high r) (G Finset.univ) ≠ 0

private lemma axis_ne (n : ℕ) : axis n ≠ 0 := by
  intro h
  have he := congrFun h (Fin.last n)
  simp [axis] at he

/-- Attach the line class in the last direction. At saturation, tests
transverse to the added line are vacuous. The remaining tests are exactly
the projected tests. -/
private lemma saturate {n : ℕ} (E : List (Vec (n+1))) (hne : ∀ e ∈ E, e ≠ 0)
    (h : Detected (F 3 (reduced E))) :
    Detected (List.replicate ((n+1)*5+1) (axis n) ++ F 3 E) := by
  obtain ⟨G, hG, hcoeff⟩ := h
  let w := (n+1)*5
  let L : W (ZMod 5) (n+1) := bE w (fun _ => 0) (fun j => if j = 4 then G else 0)
  have hn : ∀ e ∈ reduced E, e ≠ 0 :=
    fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
  have hL : L ∈ Y (List.replicate (w+1) (axis n) ++ (F 3 (reduced E)).map (A n)) w (n+1) := by
    refine hW _ (aX 3 hn) (le_refl _) _ _ (fun _ _ => Submodule.zero_mem _) ?_ ?_ ?_
    · intro j _
      split_ifs with hj
      · subst j
        simpa only [show w-4-1=n*5 by dsimp [w]; omega, Nat.add_sub_cancel] using hG
      · exact Submodule.zero_mem _
    · intro j _ hj
      rw [if_neg (show j ≠ 4 by dsimp [w] at hj; omega)]
    · intro he
      omega
  refine ⟨L, ?_, ?_⟩
  · rw [bL _ (by
      intro e he
      rcases List.mem_append.mp he with h | h
      · rw [List.eq_of_mem_replicate h]
        exact axis_ne n
      · exact aX 3 hne e h)]
    refine ⟨hL.1, hL.2.2, fun I _ => ⟨aR _ _ (hL.2.1 I), ?_⟩⟩
    intro H hH
    by_cases hv : axis n ∈ H
    · have hz : z (List.replicate (w+1) (axis n) ++ F 3 E) H =
          z (List.replicate (w+1) (axis n) ++ (F 3 (reduced E)).map (A n)) H := by
        rw [bB, bB, bT, bc, bc]
        rw [show z ((reduced E).map (A n)) H = z E H from
          f2 E H hv _ (fun _ => decide_eq_true_iff)]
      have ht := bx _ (w-(n+1)) H (hL.2.1 I)
      rwa [show n+1-Module.finrank (ZMod 5) H=1 by omega, ← hz] at ht
    · have hz : w+1 ≤ z (List.replicate (w+1) (axis n) ++ F 3 E) H := by
        rw [bB, cN, if_neg hv]
        omega
      change aq H (w-(n+1)+1-z (List.replicate (w+1) (axis n) ++ F 3 E) H) (L I)
      rw [show w-(n+1)+1-z (List.replicate (w+1) (axis n) ++ F 3 E) H = 0 by omega]
      exact dv _ _
  · have ht : ai 4 L = G := by
      rw [show L = bE w (fun _ => 0) (fun j => if j = 4 then G else 0) from rfl,
        fC, if_pos (show 4 ≤ w by dsimp [w]; omega), if_pos rfl]
    have hy := congrArg (fun f : W (ZMod 5) n => coeff (high n) (f Finset.univ)) ht
    have full : insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) =
        Finset.univ := by
      ext i
      exact Fin.lastCases (by simp) (fun j => by simp) i
    simp only [ai, full] at hy
    rw [coeff_C_mul, bD] at hy
    have hs : (Fin.snoc (fun i => high n i) 4 : Fin (n+1) → ℕ) =
        fun _ => 4 := by
      funext i
      exact Fin.lastCases (by simp) (fun j => by simp [high]) i
    rw [hs] at hy
    intro hz
    exact hcoeff (hy.symm.trans (by rw [← show high (n+1) =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin (n+1) => 4) from rfl, hz, mul_zero]))

/-- Release one copy while keeping the detected class. We keep at least
`ak E` temporary copies. The two inequalities in the proof are exactly the
two possible exterior degrees in the one-copy quotient. -/
private lemma release {n : ℕ} (E : List (Vec (n+1))) (hne : ∀ e ∈ E, e ≠ 0)
    (hd : ak E ≤ 1)
    (hmiss : ∀ H : Submodule (ZMod 5) (Vec (n+1)),
      Module.finrank (ZMod 5) H + 1 = n+1 → 2 ≤ z E H)
    (t : ℕ) (ht : ak E ≤ t)
    (h : Detected (List.replicate (t+1) (axis n) ++ F 3 E)) :
    Detected (List.replicate t (axis n) ++ F 3 E) := by
  let w := (n+1)*5
  let v := axis n
  let L := List.replicate t v ++ F 3 E
  obtain ⟨G, hG, hcoeff⟩ := h
  have hL : ∀ e ∈ L, e ≠ 0 := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · rw [List.eq_of_mem_replicate h]
      exact axis_ne n
    · exact aX 3 hne e h
  have closed : M G = 0 := by
    funext I
    have hi := Finset.card_le_univ I
    rw [Fintype.card_fin] at hi
    exact (c0 hG).1 I (by omega)
  have hin : G ∈ Y (v :: L) w (n+1) := by simpa [L, List.replicate_succ] using hG
  suffices ∃ G' ∈ Y L w (n+1), M G' = 0 ∧ ∃ P ∈ Y (v :: L) w (n+1-1),
      G' = G - M P by
    obtain ⟨G', hG', _, P, _, hP⟩ := this
    refine ⟨G', hG', ?_⟩
    rw [hP, Pi.sub_apply, coeff_sub, show coeff (high (n+1)) (M P Finset.univ) = 0
      from ln (p := 5) P, sub_zero]
    exact hcoeff
  refine kE L hL v (axis_ne n) w (n+1) ?_ hin closed
  intro H hH hv e he hev
  let Q := ab (E.map (q e))
  have hQ : ∀ a ∈ Q, a ≠ 0 := by
    intro a ha hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hb', hlast⟩ := List.mem_filter.mp hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb'
    apply hne c hc
    apply e.injective
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [az] using of_decide_eq_true hlast
    · simpa [S] using congrFun hz j
  have hproj : ab (L.map (q e)) = F 3 Q := by
    have hempty : ab ((List.replicate t v).map (q e)) = [] := by
      rw [List.map_replicate, fz, show (q e) v = Pi.single (Fin.last n) 1 from hev,
        if_neg (by simp [az])]
    rw [show L = List.replicate t v ++ F 3 E from rfl, List.map_append, fD, hempty,
      List.nil_append, bT, dY]
  have hbound : ak Q + 2 ≤ ak E + z E H := by
    have hh := d1 (E.map (q e))
    rwa [c8 e E, ← he, bw] at hh
  have hsize : z L H = t + 3*z E H := by
    rw [show L = List.replicate t v ++ F 3 E from rfl, bB, cN, if_neg hv, bc]
  have := hmiss H hH
  rw [hproj]
  dsimp only [w]
  constructor
  · intro hw hc
    have hi := mm n Q hQ _ _ hc
    omega
  · intro _ hw hc
    have hi := mm n Q hQ _ _ hc
    omega

private lemma descend {n : ℕ} (E : List (Vec (n+1))) (hne : ∀ e ∈ E, e ≠ 0)
    (hd : ak E ≤ 1)
    (hmiss : ∀ H : Submodule (ZMod 5) (Vec (n+1)),
      Module.finrank (ZMod 5) H + 1 = n+1 → 2 ≤ z E H)
    (h : Detected (F 3 (reduced E))) (t : ℕ) (ht : ak E ≤ t) (hu : t ≤ (n+1)*5+1) :
    Detected (List.replicate t (axis n) ++ F 3 E) := by
  induction he : (n+1)*5+1-t generalizing t with
  | zero =>
    have : t = (n+1)*5+1 := by omega
    subst t
    exact saturate E hne h
  | succ m ih =>
    exact release E hne hd hmiss t ht (ih (t+1) (by omega) (by omega) (by omega))

/-- The deficiency-zero induction keeps the central complement. -/
private lemma central_zero (n : ℕ) (E : List (Vec n)) (hne : ∀ e ∈ E, e ≠ 0)
    (hd : ak E = 0) : Detected (F 3 E) := by
  induction n with
  | zero =>
    refine ⟨b7 (ZMod 5) 0, ?_, ?_⟩
    · refine ⟨fun I hi => ?_, fun I => ?_, fun h => by omega⟩
      · rw [Subsingleton.elim I ∅] at hi
        exact (hi rfl).elim
      · rw [Subsingleton.elim I ∅]
        simp only [b7, if_true, Nat.zero_mul, Nat.sub_zero]
        exact Submodule.subset_span ⟨∅, rfl, eq_top_iff.mpr (fun a _ => by
          rw [Subsingleton.elim a 0]
          exact Submodule.zero_mem _), by simp⟩
    · rw [Subsingleton.elim (Finset.univ : Finset (Fin 0)) ∅,
        Subsingleton.elim (high 0) 0]
      simp [b7]
  | succ n ih =>
    have hmiss : ∀ H : Submodule (ZMod 5) (Vec (n+1)),
        Module.finrank (ZMod 5) H + 1 = n+1 → 2 ≤ z E H := by
      intro H hH
      have hh := (c2 E 0).mp (le_of_eq hd) H
      rw [Nat.add_right_cancel hH, Nat.add_sub_cancel_left, zero_add] at hh
      exact hh
    have hn : ∀ e ∈ reduced E, e ≠ 0 :=
      fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
    have h0 : ak (reduced E) = 0 := Nat.eq_zero_of_le_zero (by
      rw [← hd]
      simpa [reduced] using jk E)
    simpa using descend E hne (by omega) hmiss (ih (reduced E) hn h0) 0 (by omega) (by omega)

/-- At deficiency at most one stop one step earlier. The hypothesis on
the projection is supplied by the choice of coordinates. -/
theorem central_one {n : ℕ} (E : List (Fin (n+1) → ZMod 5)) (hne : ∀ e ∈ E, e ≠ 0)
    (hd : ak E ≤ 1)
    (hmiss : ∀ H : Submodule (ZMod 5) (Fin (n+1) → ZMod 5),
      Module.finrank (ZMod 5) H + 1 = n+1 → 2 ≤ z E H)
    (hp : ak ((E.map (S n)).filter (fun w => decide (w ≠ 0))) = 0) :
    ∃ P ∈ cQ (Pi.single (Fin.last n) 1 :: F 3 E) ((n+1)*4),
      coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin (n+1) => 4)) P ≠ 0 := by
  have hn : ∀ e ∈ reduced E, e ≠ 0 :=
    fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨G, hG, hc⟩ :=
    descend E hne hd hmiss (central_zero n (reduced E) hn hp) 1 hd (by omega)
  refine ⟨G Finset.univ, ?_, hc⟩
  simpa only [show (n+1)*5-(n+1)=(n+1)*4 by omega, List.replicate_succ,
    List.replicate_zero, List.cons_append, List.nil_append] using hG.2.1 Finset.univ

#print axioms central_one
end AJT.Graded
end
